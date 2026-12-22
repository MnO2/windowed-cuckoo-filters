# windowed-cuckoo-filter

[![crates.io](https://img.shields.io/crates/v/windowed-cuckoo-filter.svg)](https://crates.io/crates/windowed-cuckoo-filter)
[![docs.rs](https://img.shields.io/docsrs/windowed-cuckoo-filter)](https://docs.rs/windowed-cuckoo-filter)
[![CI](https://github.com/MnO2/windowed-cuckoo-filters/actions/workflows/ci.yml/badge.svg)](https://github.com/MnO2/windowed-cuckoo-filters/actions/workflows/ci.yml)
![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)
![MSRV 1.73](https://img.shields.io/badge/rustc-1.73%2B-orange)

[English](README.md) | **繁體中文**

Windowed cuckoo filter 的 Rust 實作，演算法以 Lean 4 證明正確。

Cuckoo filter 和 Bloom filter 一樣是近似集合：回答「這個 key 在不在集合裡？」時沒有 false negative，false positive rate 小且可調——但它還支援**刪除**。本 crate 實作的是 Schmitz、Zentgraf、Rahmann 在 [*Smaller and More Flexible Cuckoo Filters*](https://arxiv.org/abs/2505.05847)（ALENEX 2026）提出的 *windowed* 變體，解決了 cuckoo filter 長年的兩個痛點：

- **任意表長。** 不必向上取到 2 的冪次（最糟會浪費近一半記憶體）。
- **每個 key 約 `1.06 · (k + 2)` bits**（false positive rate 為 `2⁻ᵏ`），比 Bloom filter（`1.44 · k`）與傳統 cuckoo filter（`1.05 · (k + 3)`）都小。FPR 0.37% 時是 10.6 bits/key。

這份實作另外做到的：

- **快。** 在 cache 內一次查詢約 3 ns；十億個 key 的 filter 每秒 5000 萬次查詢，批次介面接近每秒一億次。見[效能](#效能)。
- **插入穩健。** 插入失敗會 rollback、filter 完全不變；同一個 key 可插入數十億次；eviction 採用一層 lookahead，大型 filter 上比單純 random walk 快 1.6–1.9 倍。
- **演算法經過驗證。** Lean 4 模型證明了對任意操作序列都沒有 false negative（以及其他性質），Rust 程式碼再以逐狀態比對的方式對照該模型。這句話精確的意思與界線見[驗證](#驗證)。
- **零相依**，只有兩個很小的 `unsafe` 函式（prefetch 指令與表的記憶體配置）。

## 快速開始

```bash
cargo add windowed-cuckoo-filter
```

或在 `Cargo.toml` 中加入：

```toml
[dependencies]
windowed-cuckoo-filter = "0.1"
```

API 文件：[docs.rs/windowed-cuckoo-filter](https://docs.rs/windowed-cuckoo-filter)。

```rust
use windowed_cuckoo_filter::WindowedCuckooFilter;

// 100 萬個 key、false positive rate 至多 0.1%：每個 key 12.8 bits。
let mut filter = WindowedCuckooFilter::with_false_positive_rate(1_000_000, 0.001);

filter.insert("alice").unwrap();
assert!(filter.contains("alice")); // 插入過的一定查得到
assert!(filter.remove("alice"));   // 可刪除
assert!(!filter.contains("alice"));
```

用 builder 可以控制更多參數，也有更快的路徑：

```rust
use windowed_cuckoo_filter::{mix64, WindowedCuckooFilter};

let mut filter = WindowedCuckooFilter::builder()
    .capacity(10_000_000)   // 任意數量的 key
    .fingerprint_bits(8)    // k；或 .false_positive_rate(0.004)
    .window_size(2)         // 2：最省空間（預設）。4：插入快很多
    .build()
    .unwrap();

// 任何實作 `Hash` 的型別都能當 key。
filter.insert(&42u64).unwrap();

// 手上已有品質良好的 64-bit hash？可以跳過 key hashing。
filter.insert_hash(mix64(7)).unwrap();
assert!(filter.contains_hash(mix64(7)));

// 大型 filter：批次介面會 prefetch，讓多個 key 的 cache miss 重疊。
let keys: Vec<u64> = (0..1000).collect();
let mut present = vec![false; keys.len()];
filter.contains_batch(&keys, &mut present);

// 自描述、反序列化時完整驗證的序列化格式。
let bytes = filter.to_bytes();
let restored = WindowedCuckooFilter::from_bytes(&bytes).unwrap();
assert!(restored.contains(&42u64));
```

`cargo run --release --example basic` 會把整套 API 走一遍。

## 行為保證

- 插入過且尚未刪除的 key，查詢一定回報存在。
- `insert` 要嘛存入，要嘛回傳 `Err(FilterFull)` 且 filter **完全**不變；先前的 key 不會遺失。
- 同一個 key 可以插入超過 2³²（約 43 億）次，也可以刪除同樣多次。
- `contains` 只需要 `&self`，且 filter 是 `Sync`：任意多個執行緒可同時查詢。修改需要 `&mut self`。
- 只能刪除曾經插入過的 key。（所有 cuckoo filter 皆然：刪除從未插入的 key，可能因 fingerprint 碰撞而刪到別的 key。）

## 參數怎麼選

| `k`（fingerprint bits） | bits/slot（`l = 2`） | bits/key | 滿載時的 false positive rate |
| ---: | ---: | ---: | ---: |
| 6 | 8 | 8.5 | 1.5% |
| 8 | 10 | 10.6 | 0.37% |
| 10 | 12 | 12.8 | 0.092% |
| 14 | 16 | 17.0 | 0.0057% |
| 20 | 22 | 23.4 | 0.00009% |

- **`window_size(2)`**（預設）：每個 slot `k + 2` bits，填到 94%。最省空間。
- **`window_size(4)`**：每個 slot `k + 3` bits，填到 97.5%。每個 slot 多 1 bit，但接近滿載時插入快 2–3 倍，而且 fingerprint 很短時依然可靠。
- 用 `window_size(2)` 的大型 filter 請選 `k ≥ 7`。fingerprint 種類太少時，隨著 filter 變大，會出現一小群 key 互搶同幾個 slot 的結構，插入會在未達容量前失敗（`k = 4`、200 萬個 key 時，約十個 filter 就有一個）。詳見 [docs/design.md](docs/design.md#7-overflow-counts)。

## 效能

Apple M4 Pro、單執行緒，單位為每秒百萬次操作。Filter 以隨機 64-bit hash 填到設計容量（`cargo bench`）。

| keys | `l` | `k` | bits/key | 插入 | 插入（批次） | 查詢 | 查詢（批次） | 刪除 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10⁶ | 2 | 8 | 10.7 | 30 | 35 | 320 | 365 | 126 |
| 10⁶ | 4 | 8 | 11.3 | 58 | 69 | 315 | 383 | 159 |
| 10⁸ | 2 | 8 | 10.6 | 7.5 | 10.4 | 51 | 111 | 29 |
| 10⁸ | 4 | 8 | 11.3 | 14.9 | 26.8 | 51 | 109 | 33 |
| 10⁹ | 2 | 8 | 10.6 | 6.6 | 9.1 | 50 | 97 | 27 |
| 10⁹ | 4 | 8 | 11.3 | 13.3 | 24 | 48 | 97 | 29 |

100 萬個 key 時整張表在 cache 內；10⁸ 以上每次查詢是兩個（同時發出的）cache miss，批次介面則讓多個 key 的 miss 互相重疊。

### 與其他 Rust filter 的比較

一億個 key（filter 已超出 cache）；凡是可指定 hasher 的 filter 一律使用 aHash：

| filter | bits/key | false positive rate | 插入 | 查詢 | 刪除 |
| --- | ---: | ---: | ---: | ---: | ---: |
| **本 crate**，`l=2, k=8` | 10.6 | 0.37% | 7.1 | 44 | 27 |
| **本 crate**，批次介面 | 10.6 | 0.37% | 10.4 | 97 | – |
| `fastbloom` 0.17（Bloom） | 11.7 | 0.37% | 29.9 | 36–38 | 不支援 |
| `qfilter` 0.3（quotient） | 14.9 | 0.15% | 13.3 | 19–26 | 12 |
| `xorf` 0.13 `BinaryFuse8`（靜態） | 9.0 | 0.39% | 一次建構 | 112–116 | 不支援 |
| `cuckoofilter` 0.5（傳統 cuckoo，8-bit slot） | 10.7 | 2.3% | 20.1 | 28–40 | 28 |
| **本 crate**，`l=4, k=5`（8-bit slot） | 8.2 | 3.1% | 14.1 | 44 | 30 |

- 在同時支援插入**與**刪除的 filter 中，它最小，查詢也是量到最快的。
- Bloom filter 插入約快四倍（它不需要 eviction），但大 9% 且不能刪除。
- 靜態的 binary fuse filter 更小、查詢更快；key 集合永不變動時請用它。
- 傳統 cuckoo filter 為 2 的冪次表長付出代價：這裡是 10.7 bits/key，相同 slot 寬度下本 crate 是 8.2。

量測方法、完整表格、與論文數字的對照，以及如何重現：[docs/benchmarks.md](docs/benchmarks.md)（英文）。

## 運作原理

每個 slot 存放 `k`-bit fingerprint、一個 *choice bit* 與 `log2(l)` 個 *window-offset bits*，在位元陣列中緊密排列。

```text
 slots   0     1     2     3     4     5     6    ...
       +-----+-----+-----+-----+-----+-----+-----+
       |     |     |     |     |     |     |     |
       +-----+-----+-----+-----+-----+-----+-----+
 window 0 [---------]
 window 1       [---------]            每個 slot 位置都是一個視窗的起點（l = 2）
 window 2             [---------]
```

- key 經 hash 得到 fingerprint 與第一個視窗 `w0`；第二個視窗是 `(w0 + offset(fingerprint)) mod W`，回推時改用減法，choice bit 記錄一個已存入的 fingerprint 位於兩者中的哪一個。這對任何視窗數 `W` 都成立，所以表長可以是任意值。
- 視窗互相重疊，因此只用兩格的視窗就能填到 96.5%（互不重疊、兩格的 bucket 只能到 89.7%）。每次查詢只比對四個 slot 而非八個，省下一個 fingerprint bit。
- 查詢時每個視窗只需一次 64-bit 讀取，再用 bit-parallel 的零欄位測試一次比對所有 slot；兩個視窗之間沒有分支，兩條 cache line 會平行載入。
- 插入時若候選 slot 全滿，就踢走其中一個住戶：優先踢能立刻搬到空位的（一層 lookahead），否則隨機踢。步數用盡時以 undo log 把表格逐 bit 還原。

細節請見 [docs/design.md](docs/design.md)（英文），其中包含兩個論文未提及、在開發過程中靠量測發現的問題：offset hash 不能是乘法 hash；以及大型 filter 搭配短 fingerprint 時的一種失敗模式，由 overflow counts 解決。

## 驗證

`lean/` 目錄是一個可執行的 Lean 4 演算法模型與機器檢查的證明（只用 Lean core、不依賴 Mathlib；`lake build` 約十秒）。對於經由**任意**插入與刪除序列所能到達的每一個狀態：

| 定理 | 內容 |
| --- | --- |
| `no_false_negatives` | 插入過且未刪除的 key 一定回報存在。 |
| `contains_iff_bag` | 查詢為真**若且唯若**有已存入的 key 與它的 fingerprint、第一視窗都相同。False positive 只可能來自這種碰撞。 |
| `insert_ok` | 插入成功恰好增加該 key 的一份副本，其餘完全不變——整個 eviction 過程都算在內。 |
| `insert_fail` | 插入失敗時表格不變（rollback 邏輯本身被證明）。 |
| `bwd_fwd`、`slot_lt` 等 | 兩個視窗之間的移動互為反函數，且所有 slot 存取都不越界，對任意表長成立。 |
| `accepted_le_occupied_reach` | 被接受的相異 (fingerprint, 視窗) 配對數至多為已佔用 slot 數：false positive 上界背後的計數事實。 |
| `swar_zero_*`、`swar_match_*` | Bit-parallel 比對對全部 84 種支援的 slot 形狀都正確。 |

全部沒有 `sorry`；若主要定理依賴 Lean 三個標準公理以外的東西，build 會失敗。

**這不代表什麼。** 證明的對象是模型，不是 Rust 程式碼。兩者以*差分測試*相連：模型編譯成執行檔後，隨機操作序列（42 種表形狀、116,000 個操作，其中 44,625 次是會 rollback 的失敗插入）在**每一個**操作之後都必須得到相同的回傳值、相同的亂數產生器狀態與相同的表格（每一個 slot）。這是很強的證據，但它是測試。Bit-packed 儲存層、key hashing、批次操作與序列化只有 Rust 測試覆蓋。

[docs/verification.md](docs/verification.md)（英文）列出每個定理的精確敘述、所依賴的公理與信任邊界。

```bash
./scripts/verify.sh
```

會重建證明、稽核公理，並執行包含差分測試在內的全部 Rust 測試。

## 目錄結構

| 路徑 | 內容 |
| --- | --- |
| [`src/`](src) | Library 本體。`filter.rs`（各項操作）、`params.rs`（參數與其上限）、`geometry.rs`（hash → 視窗、slot 編碼）、`swar.rs`（bit-parallel 比對）、`table.rs`（bit-packed 儲存）、`hash.rs`（mixer、預設 hasher）、`reference.rs`（naive 測試 oracle）。 |
| [`tests/`](tests) | 公開 API 的黑箱測試；對 Lean 模型的差分測試。 |
| [`benches/`](benches) | Throughput benchmark（`cargo bench`），不依賴外部 harness。 |
| [`examples/`](examples) | `basic.rs`：API 導覽。`load_limits.rs`：量測表格能填多滿。 |
| [`lean/`](lean) | Lean 4 模型、證明與 `wcf-model` 執行檔。 |
| [`comparison/`](comparison) | 獨立 package，把本 crate 與其他 filter crate 放在一起量測。 |
| [`docs/`](docs) | [設計筆記](docs/design.md)、[驗證](docs/verification.md)、[benchmark](docs/benchmarks.md)。 |
| [`scripts/verify.sh`](scripts/verify.sh) | 一鍵重建並重新檢查所有東西。 |

## 限制

- **容量固定。** Filter 不會自動擴張。`insert` 可能回傳 `FilterFull`，呼叫端必須處理（通常是用原始 key 重建一個更大的 filter）。
- **單一寫入者。** 沒有內建的並行插入。需要時請依 hash 分片；論文正是用彼此獨立的 sub-filter 這樣做。
- **Fingerprint 最多 28 bits**（視窗為四格時 27 bits）：slot 最寬 30 bits。
- **預設 hasher 不抗 hash flooding。** 它快速且具決定性（序列化後的 filter 可在其他機器上還原）。若 key 可能被對手操控，請使用 `.hasher(std::collections::hash_map::RandomState::new())`。
- **以整數 slice 為 key 時，序列化的 filter 受限於位元組順序。** 標準函式庫把 `[u32]`、`Vec<u16>` 這類 key 當成原始記憶體做 hash，因此這種 filter 不能在 little-endian 與 big-endian 機器之間互通。
- **模型經過驗證，實作經過測試**，如上所述。

## 參考文獻

- J. E. Schmitz, J. Zentgraf, S. Rahmann. *Smaller and More Flexible Cuckoo Filters.* ALENEX 2026. [arXiv:2505.05847](https://arxiv.org/abs/2505.05847)
- B. Fan, D. G. Andersen, M. Kaminsky, M. D. Mitzenmacher. *Cuckoo Filter: Practically Better Than Bloom.* CoNEXT 2014.
- S. Walzer. *Load Thresholds for Cuckoo Hashing with Overlapping Blocks.* ACM Transactions on Algorithms 19(3), 2023.
- E. Lehman, R. Panigrahy. *3.5-Way Cuckoo Hashing for the Price of 2-and-a-Bit.* ESA 2009.

本專案是依據論文獨立撰寫的實作，與作者的[參考實作](https://gitlab.com/rahmannlab/cuckoo-filters)沒有共用任何程式碼。

## 授權

可依下列任一授權使用，由你選擇：

- Apache License, Version 2.0（[LICENSE-APACHE](LICENSE-APACHE)）
- MIT license（[LICENSE-MIT](LICENSE-MIT)）

除非你另有明確聲明，任何你有意提交並納入本專案的貢獻（依 Apache-2.0 授權之定義），都將以上述雙授權釋出，不附加任何其他條款或條件。
