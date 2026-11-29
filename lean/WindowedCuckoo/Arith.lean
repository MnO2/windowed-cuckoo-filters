/-
# Window arithmetic

The two windows of a key are `d` apart modulo the number of windows `W`. `fwd`
and `bwd` implement `(w ± d) mod W` with one conditional subtraction; here we
show that they stay in range and are mutually inverse for *every* `W`, which is
what lets the table have an arbitrary number of slots.
-/
import WindowedCuckoo.Model

namespace WCF

theorem fwd_lt {W w d : Nat} (hw : w < W) (hd : d < W) : fwd W w d < W := by
  unfold fwd; split <;> omega

theorem bwd_lt {W w d : Nat} (hw : w < W) (hd : d < W) : bwd W w d < W := by
  unfold bwd; split <;> omega

/-- Going to the second window and back returns to the first. -/
theorem bwd_fwd {W w d : Nat} (hw : w < W) (hd : d < W) : bwd W (fwd W w d) d = w := by
  unfold bwd fwd; split <;> split <;> omega

/-- Going to the first window and forth returns to the second. -/
theorem fwd_bwd {W w d : Nat} (hw : w < W) (hd : d < W) : fwd W (bwd W w d) d = w := by
  unfold bwd fwd; split <;> split <;> omega

/-- `fwd` really is addition modulo `W`. -/
theorem fwd_eq_mod {W w d : Nat} (hw : w < W) (hd : d < W) : fwd W w d = (w + d) % W := by
  unfold fwd
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- `bwd` really is subtraction modulo `W`. -/
theorem bwd_eq_mod {W w d : Nat} (hw : w < W) (hd : d < W) : bwd W w d = (w + W - d) % W := by
  unfold bwd
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- With a non-zero offset the two windows are distinct. -/
theorem fwd_ne {W w d : Nat} (hd : d < W) (hd0 : 0 < d) : fwd W w d ≠ w := by
  unfold fwd; split <;> omega

/-- There are at least two windows. -/
theorem Params.two_le_W (P : Params) : 2 ≤ P.W := by
  have := P.l_pos; have := P.l_lt; unfold Params.W; omega

/-- Every slot of every window is a valid table index. -/
theorem slot_lt (P : Params) {w j : Nat} (hw : w < P.W) (hj : j < P.l) : w + j < P.slots := by
  have := P.l_lt; unfold Params.W at hw; omega

/-- The last window ends exactly at the last slot: all `slots` are covered. -/
theorem last_window_last_slot (P : Params) : (P.W - 1) + (P.l - 1) = P.slots - 1 := by
  have := P.l_pos; have := P.l_lt; unfold Params.W; omega

end WCF
