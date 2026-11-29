/-
Bit-parallel window lemmas for 128-bit words holding windows of 2 slots of
`q` bits, `19 ≤ q ≤ 30`: `swar_zero_128_2_q` and `swar_match_128_2_q`.
-/
import WindowedCuckoo.Swar.Basic

namespace WCF.Swar

swar_shapes 128 2 19 30

end WCF.Swar
