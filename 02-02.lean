import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Real.Basic
import MIL.Common

namespace MyRing
variable {R : Type*} [Ring R]

theorem add_neg_cancel_right (a b : R) : a + b + -b = a := by
  rw [add_assoc]
  rw [add_neg_cancel]
  rw [add_zero]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  rw [← neg_add_cancel_left a b]
  rw [h]
  rw [neg_add_cancel_left a c]

theorem add_right_cancel {a b c : R} (h : a + b = c + b) : a = c := by
  rw [← add_neg_cancel_right a b]
  rw [h]
  rw [add_neg_cancel_right c b]

theorem zero_mul (a : R) : 0 * a = 0 := by
  have h : 0 * a + 0 * a = 0 * a := by
    rw [← add_mul]
    rw [add_zero]
  nth_rw 3 [← add_zero (0 * a)] at h
  apply add_left_cancel at h
  exact h

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  rw [← add_neg_cancel a] at h
  apply add_left_cancel at h
  exact symm h

theorem eq_neg_of_add_eq_zero {a b : R} (h : a + b = 0) : a = -b := by
  rw [← neg_add_cancel b] at h
  apply add_right_cancel at h
  exact h

theorem neg_neg (a : R) : - -a = a := by
  apply neg_eq_of_add_eq_zero
  rw [neg_add_cancel]

end MyRing

namespace MyRing
variable {R : Type*} [Ring R]

theorem self_sub (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg]
  rw [add_neg_cancel]

theorem two_mul (a : R) : 2 * a = a + a := by
  rw [← one_add_one_eq_two]
  rw [add_mul]
  repeat rw [one_mul]

end MyRing

section
variable {G : Type*} [Group G]

namespace MyGroup

theorem mul_inv_cancel (a : G) : a * a⁻¹ = 1 := by
  rw [← one_mul (a * a⁻¹)]
  rw [← inv_mul_cancel a⁻¹]
  rw [mul_assoc]
  nth_rw 2 [← mul_assoc]
  rw [inv_mul_cancel]
  rw [one_mul]


theorem mul_one (a : G) : a * 1 = a := by
  rw [← inv_mul_cancel a]
  rw [← mul_assoc]
  rw [mul_inv_cancel]
  rw [one_mul]

theorem mul_inv_rev (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_assoc]
  rw [mul_assoc a b]
  rw [mul_inv_cancel b]
  rw [mul_one]
  rw [mul_inv_cancel]

end MyGroup

end
