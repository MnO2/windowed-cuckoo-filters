/-
# The bit-parallel window operations (`src/swar.rs`)

The implementation inspects a whole window of `l` slots of `q` bits with a few
word operations instead of a loop:

```
zero(x)    = (x - LO) & !x & HI          LO = lowest bit of every field
match(x,p) = zero((x ^ p) & MASK)        HI = highest bit of every field
```

For every window shape the implementation can use, this module proves, with
the masks spelled out as literals:

* `swar_zero_B_l_q` – with `y = x & MASK` and `e = (y - LO) & !y & HI`:
    * if no field of `y` is zero then `e = 0`;
    * if field `j` is the *first* zero field, then the bits of `e` in fields
      `0..j` are exactly the top bit of field `j`.
  Hence `e ≠ 0` iff the window has a zero field, and `trailing_zeros(e)` is
  `j*q + q - 1` for the first zero field `j` (which `field_index` turns back
  into `j`, see `fieldIndex_top`).

* `swar_match_B_l_q` – for a fingerprint `fp < 2^k` and either choice bit, the
  pattern `fp * LO | OFFSETS [| CHOICE]` holds the entry
  `fp | c << k | j << (k+1)` in field `j`, so field `j` of `(x ^ pattern) & MASK`
  is zero iff slot `j` of the window equals that entry.

`B` is the word size (64 or 128 bits). Shapes covered: every `l ∈ {2, 4}` and
slot width `q` the filter supports (`6 ≤ q ≤ 30` for `l = 2`, `7 ≤ q ≤ 30` for
`l = 4`), in 64-bit words whenever `l * q ≤ 64` and in 128-bit words always.

These are finite statements about fixed-width bit-vectors and are discharged
by `bv_decide` (bit-blasting to SAT, with the certificate checked by Lean's
verified LRAT checker, run as compiled code). Unlike the rest of the
development, each of them therefore depends on one extra reflection axiom of
its own, `<theorem>._native.bv_decide.ax_…`, in addition to the three standard
ones (see `Audit.lean`). Nothing outside this module uses these theorems.

The proof generator is in `Swar/Basic.lean`; the 84 shapes are instantiated in
the seven files imported below.
-/
import WindowedCuckoo.Swar.Basic
import WindowedCuckoo.Swar.W64L2a
import WindowedCuckoo.Swar.W64L2b
import WindowedCuckoo.Swar.W64L4
import WindowedCuckoo.Swar.W128L2a
import WindowedCuckoo.Swar.W128L2b
import WindowedCuckoo.Swar.W128L4a
import WindowedCuckoo.Swar.W128L4b
