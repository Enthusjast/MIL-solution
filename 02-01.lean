import MIL.Common
import Mathlib.Data.Real.Basic

example (a b c : ℝ) : a * b * c = b * (a * c) := by
  rw [mul_comm a b]
  rw [mul_assoc b a c]

example (a b c : ℝ) : c * b * a = b * (a * c) := by
  rw [mul_comm c b]
  rw [mul_assoc b c a]
  rw [mul_comm a c]

example (a b c : ℝ) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc b a c]
  rw [← mul_comm a b]
  rw [mul_assoc a b c]

example (a b c : ℝ) : a * (b * c) = b * (c * a) := by
  rw [mul_comm]
  rw [mul_assoc]

example (a b c : ℝ) : a * (b * c) = b * (a * c) := by
  repeat rw [mul_comm a]
  rw [mul_assoc b]

example (a b c d e f : ℝ) (h : b * c = e * f) : a * b * c * d = a * e * f * d := by
  rw [mul_assoc a b c]
  rw [h]
  rw [mul_assoc a e f]

example (a b c d : ℝ) (hyp : c = b * a - d) (hyp' : d = a * b) : c = 0 := by
  rw [hyp]
  rw[hyp']
  rw [mul_comm]
  rw [sub_self]

section
variable (a b : ℝ)

example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b :=
  calc
    (a + b) * (a + b) = a * a + b * a + (a * b + b * b) := by
      rw [mul_add, add_mul, add_mul]
    _ = a * a + (b * a + a * b) + b * b := by
      rw [← add_assoc, add_assoc (a * a)]
    _ = a * a + 2 * (a * b) + b * b := by
      rw [mul_comm b a, ← two_mul]

end

section
variable (a b c d : ℝ)

example : (a + b) * (c + d) = a * c + a * d + b * c + b * d := by
  rw [mul_add, add_mul, add_mul]
  rw [← add_assoc]
  rw [add_right_comm (a*c) (b*c) (a*d)]

example (a b : ℝ) : (a + b) * (a - b) = a ^ 2 - b ^ 2 :=
  calc
    (a + b) * (a - b) = a * (a - b) + b * (a - b) := by
      rw [add_mul]
    _ = a * a - a * b + b * a - b * b := by
      rw [mul_sub a, mul_sub b]
      repeat rw [add_sub]
    _ = a ^ 2 - b ^ 2 := by
      rw [pow_two a, pow_two b]
      rw [mul_comm b a]
      simp

end
