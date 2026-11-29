/-
Bit-parallel window lemmas for 128-bit words holding windows of 4 slots of
`q` bits, `19 ≤ q ≤ 30`: `swar_zero_128_4_q` and `swar_match_128_4_q`.
-/
import WindowedCuckoo.Swar.Basic

namespace WCF.Swar

swar_shapes 128 4 19 30

end WCF.Swar
