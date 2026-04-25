import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MIL.Common

variable (a b c d e : ℝ)
open Real

example (h₀ : a ≤ b) (h₁ : b < c) (h₂ : c ≤ d) (h₃ : d < e) : a < e := by
  calc a < c := lt_of_le_of_lt h₀ h₁
    _ < e := lt_of_le_of_lt h₂ h₃

example (h₀ : d ≤ e) : c + exp (a + d) ≤ c + exp (a + e) := by
  apply add_le_add_left
  have h₁ : a + d ≤ a + e := by
    apply add_le_add_left h₀ a
  apply exp_le_exp.2 h₁

example (h : a ≤ b) : log (1 + exp a) ≤ log (1 + exp b) := by
  have h₀ : 0 < 1 + exp a := by
    linarith [exp_pos a]
  apply log_le_log h₀
  apply add_le_add_left
  rw [exp_le_exp]
  exact h

example (h : a ≤ b) : c - exp b ≤ c - exp a := by
  apply add_le_add_left
  apply neg_le_neg
  apply exp_le_exp.2 h

example : |a*b| ≤ (a^2 + b^2)/2 := by
  have h1 : 0 ≤ a ^ 2 - 2 * a * b + b ^ 2
  calc
    a ^ 2 - 2 * a * b + b ^ 2 = (a - b) ^ 2 := by ring
    _ ≥ 0 := by apply pow_two_nonneg
  have h2 : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by linarith
  have h3 : 0 ≤ a ^ 2 + 2 * a * b + b ^ 2
  calc
    a ^ 2 + 2 * a * b + b ^ 2 = (a + b) ^ 2 := by ring
    _ ≥ 0 := by apply pow_two_nonneg
  have h4 : - (a * b) ≤ (a ^ 2 + b ^ 2) / 2 := by linarith
  apply abs_le'.mpr
  constructor
  exact h2
  exact h4
