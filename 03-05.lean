import MIL.Common
import Mathlib.Data.Real.Basic

namespace C03S05

section

variable {x y : ℝ}

namespace MyAbs

theorem le_abs_self (x : ℝ) : x ≤ |x| := by
  apply le_abs.2
  left
  apply le_refl

theorem neg_le_abs_self (x : ℝ) : -x ≤ |x| := by
  apply le_abs.2
  right
  apply le_refl

theorem abs_add (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  apply abs_le.2
  constructor
  linarith [le_abs_self x, le_abs_self y, neg_le_abs_self x, neg_le_abs_self y]
  linarith [le_abs_self x, le_abs_self y]

theorem lt_abs : x < |y| ↔ x < y ∨ x < -y := by
  constructor
  intro h
  rcases le_or_gt 0 y with hy | hy
  left
  rw [abs_of_nonneg hy] at h
  exact h
  right
  rw [abs_of_neg hy] at h
  exact h
  intro h
  rcases h with h1 | h2
  have : y ≤ |y| := by apply le_abs_self
  linarith
  have : -y ≤ |y| := by apply neg_le_abs_self
  linarith

theorem abs_lt : |x| < y ↔ -y < x ∧ x < y := by
  constructor
  intro h
  rcases le_or_gt 0 x with hx | hx
  constructor
  rw [abs_of_nonneg hx] at h
  linarith
  rw [abs_of_nonneg hx] at h
  linarith
  constructor
  rw [abs_of_neg hx] at h
  linarith
  rw [abs_of_neg hx] at h
  linarith
  intro h
  rcases le_or_gt 0 x with hx | hx
  rw [abs_of_nonneg hx]
  linarith
  rw [abs_of_neg hx]
  linarith

end MyAbs

end

example {z : ℝ} (h : ∃ x y, z = x ^ 2 + y ^ 2 ∨ z = x ^ 2 + y ^ 2 + 1) : z ≥ 0 := by
  rcases h with ⟨x, y, h | h⟩; repeat (rw [h]; linarith [pow_two_nonneg x, pow_two_nonneg y])


example {x : ℝ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have : (x + 1) * (x - 1) = 0 := by
    ring
    linarith
  apply eq_zero_or_eq_zero_of_mul_eq_zero at this
  rcases this with h' | h'
  right
  linarith
  left
  linarith

example {x y : ℝ} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  have : (x + y) * (x - y) = 0 := by
    ring
    linarith
  apply eq_zero_or_eq_zero_of_mul_eq_zero at this
  rcases this with h' | h'
  right
  linarith
  left
  linarith

section
variable {R : Type*} [CommRing R] [IsDomain R]
variable (x y : R)

example (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have : (x + 1) * (x - 1) = 0 := by
    ring
    rw [h]
    norm_num
  apply eq_zero_or_eq_zero_of_mul_eq_zero at this
  rcases this with h' | h'
  right
  exact eq_neg_iff_add_eq_zero.2 h'
  left
  exact eq_of_sub_eq_zero h'

example (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  have : (x + y) * (x - y) = 0 := by
    ring
    rw [h]
    norm_num
  apply eq_zero_or_eq_zero_of_mul_eq_zero at this
  rcases this with h' | h'
  right
  exact eq_neg_iff_add_eq_zero.2 h'
  left
  exact eq_of_sub_eq_zero h'

end

example (P Q : Prop) : P → Q ↔ ¬P ∨ Q := by
  constructor
  intro h
  by_cases h' : P
  right
  apply h h'
  left
  apply h'
  intro h
  intro h'
  rcases h with hp | hp
  contradiction
  apply hp
