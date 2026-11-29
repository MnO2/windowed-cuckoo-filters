/-
Bit-parallel window lemmas for 64-bit words holding windows of 4 slots of
`q` bits, `7 ≤ q ≤ 16`: `swar_zero_64_4_q` and `swar_match_64_4_q`.
-/
import WindowedCuckoo.Swar.Basic

namespace WCF.Swar

swar_shapes 64 4 7 16

end WCF.Swar
