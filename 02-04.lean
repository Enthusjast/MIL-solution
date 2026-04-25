import MIL.Common
import Mathlib.Data.Real.Basic

namespace C02S04

section
variable (a b c d : ℝ)

example : max a b = max b a := by
  apply le_antisymm
  repeat
    apply max_le
    apply le_max_right
    apply le_max_left

example : min (min a b) c = min a (min b c) := by
  apply le_antisymm
  apply le_min
  apply le_trans (min_le_left (min a b) c) (min_le_left a b)
  apply le_min
  apply le_trans (min_le_left (min a b) c) (min_le_right a b)
  apply le_trans (min_le_right (min a b) c)
  apply le_refl
  apply le_min
  apply le_min
  apply min_le_left a (min b c)
  apply le_trans (min_le_right a (min b c)) (min_le_left b c)
  apply le_trans (min_le_right a (min b c)) (min_le_right b c)

theorem aux : min a b + c ≤ min (a + c) (b + c) := by
  apply le_min
  apply add_le_add_right
  exact min_le_left a b
  apply add_le_add_right
  exact min_le_right a b

example : min a b + c = min (a + c) (b + c) := by
  apply le_antisymm
  apply aux
  have h : min (a + c) (b + c) + -c ≤ min (a + c + -c) (b + c + -c) := by
    apply aux (a + c) (b + c) (-c)
  repeat rw [add_assoc, add_neg_cancel, add_zero] at h
  linarith

example : |a| - |b| ≤ |a - b| := by
  nth_rw 1 [← sub_add_cancel a b]
  linarith [abs_add (a - b) b]

end

section
variable (w x y z : ℕ)

example (h : x ∣ w) : x ∣ y * (x * z) + x ^ 2 + w ^ 2 := by
  have h1 : x ∣ y * (x * z) := by
    rw [← mul_assoc, mul_comm, ← mul_assoc]
    apply dvd_mul_left
  have h2 : x ∣ x ^ 2 := by
    apply dvd_mul_left
  have h3 : x ∣ w ^ 2 := by
    apply dvd_mul_of_dvd_right
    exact h
  exact dvd_add (dvd_add h1 h2) h3

end

section
variable (m n : ℕ)

example : Nat.gcd m n = Nat.gcd n m := by
  apply Nat.dvd_antisymm
  apply Nat.dvd_gcd
  apply Nat.gcd_dvd_right
  apply Nat.gcd_dvd_left
  apply Nat.dvd_gcd
  apply Nat.gcd_dvd_right
  apply Nat.gcd_dvd_left

end
