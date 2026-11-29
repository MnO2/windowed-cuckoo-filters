/-
Bit-parallel window lemmas for 64-bit words holding windows of 2 slots of
`q` bits, `6 ≤ q ≤ 18`: `swar_zero_64_2_q` and `swar_match_64_2_q`.
-/
import WindowedCuckoo.Swar.Basic

namespace WCF.Swar

swar_shapes 64 2 6 18

end WCF.Swar
