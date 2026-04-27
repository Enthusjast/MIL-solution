import MIL.Common
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace C03S04

example {m n : ℕ} (h : m ∣ n ∧ m ≠ n) : m ∣ n ∧ ¬n ∣ m := by
  constructor
  apply h.1
  intro h'
  apply h.2
  apply dvd_antisymm h.1 h'

example {x y : ℝ} : x ≤ y ∧ ¬y ≤ x ↔ x ≤ y ∧ x ≠ y := by
  constructor
  intro h
  constructor
  apply h.1
  intro h'
  apply h.2
  rw [h']
  intro h
  constructor
  apply h.1
  intro h'
  apply h.2
  apply le_antisymm h.1 h'

theorem aux {x y : ℝ} (h : x ^ 2 + y ^ 2 = 0) : x = 0 := by
  have h' : x ^ 2 = 0 := by
    apply le_antisymm
    calc
      x ^ 2 ≤ x ^ 2 + y ^ 2 := by linarith [pow_two_nonneg y]
      _ = 0 := by apply h
    apply pow_two_nonneg x
  apply pow_eq_zero h'

example (x y : ℝ) : x ^ 2 + y ^ 2 = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  intro h
  constructor
  apply aux h
  rw [add_comm] at h
  apply aux h
  intro h
  calc
    x ^ 2 + y ^ 2 = 0 ^ 2 + 0 ^ 2 := by rw [h.1, h.2]
    _ = 0 := by linarith

example : ¬Monotone fun x : ℝ ↦ -x := by
  rw [Monotone]
  push_neg
  use 0, 1
  norm_num

section
variable {α : Type*} [PartialOrder α]
variable (a b : α)

example : a < b ↔ a ≤ b ∧ a ≠ b := by
  rw [lt_iff_le_not_ge]
  constructor
  intro h
  constructor
  apply h.1
  intro h'
  apply h.2
  rw [h']
  intro h
  constructor
  apply h.1
  intro h'
  apply h.2
  apply le_antisymm h.1 h'

end

section
variable {α : Type*} [Preorder α]
variable (a b c : α)

example : ¬a < a := by
  rw [lt_iff_le_not_ge]
  intro h
  apply h.2
  apply h.1

example : a < b → b < c → a < c := by
  simp only [lt_iff_le_not_ge]
  intro h1
  intro h2
  constructor
  apply le_trans h1.1 h2.1
  intro h3
  apply h1.2
  apply le_trans h2.1 h3

end
