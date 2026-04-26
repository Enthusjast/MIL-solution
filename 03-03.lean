import MIL.Common
import Mathlib.Data.Real.Basic

namespace C03S03

section
variable (a b : ℝ)

def FnUb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, f x ≤ a

def FnLb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, a ≤ f x

def FnHasUb (f : ℝ → ℝ) :=
  ∃ a, FnUb f a

def FnHasLb (f : ℝ → ℝ) :=
  ∃ a, FnLb f a

variable (f : ℝ → ℝ)

example (h : ∀ a, ∃ x, f x < a) : ¬FnHasLb f := by
  intro fnlb
  rcases fnlb with ⟨a, fnlba⟩
  rcases h a with ⟨x, hx⟩
  have : a ≤ f x := fnlba x
  linarith

example : ¬FnHasUb fun x ↦ x := by
  rintro ⟨c, hc⟩
  have : c + 1 ≤ c := hc (c + 1)
  linarith

example (h : Monotone f) (h' : f a < f b) : a < b := by
  apply lt_of_not_ge
  intro h''
  have : f b ≤ f a := h h''
  linarith

example (h : a ≤ b) (h' : f b < f a) : ¬Monotone f := by
  intro hf
  have : f a ≤ f b := hf h
  linarith

example : ¬∀ {f : ℝ → ℝ}, Monotone f → ∀ {a b}, f a ≤ f b → a ≤ b := by
  intro h
  let f := fun x : ℝ ↦ (0 : ℝ)
  have monof : Monotone f := by
    intro x y hxy
    apply le_refl
  have h' : f 1 ≤ f 0 := le_refl _
  have h'' : 1 ≤ (0 : ℝ) := h monof h'
  norm_num at h''

example (x : ℝ) (h : ∀ ε > 0, x < ε) : x ≤ 0 := by
  apply le_of_not_gt
  intro hx
  have h1 : x / 2 < x := by
    field_simp
    linarith
  have h2 : x < x / 2 := by
    apply h (x / 2)
    linarith
  linarith

end

section
variable {α : Type*} (P : α → Prop) (Q : Prop)

example (h : ¬∃ x, P x) : ∀ x, ¬P x := by
  intro x
  intro hx
  apply h
  use x

example (h : ∀ x, ¬P x) : ¬∃ x, P x := by
  rintro ⟨x, hx⟩
  apply h x
  apply hx

example (h : ∃ x, ¬P x) : ¬∀ x, P x := by
  intro h1
  rcases h with ⟨x, hx⟩
  apply hx
  apply h1 x

example (h : ¬¬Q) : Q := by
  by_contra h'
  apply h
  apply h'

example (h : Q) : ¬¬Q := by
  intro h'
  apply h'
  apply h

end

section
variable (f : ℝ → ℝ)

example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  intro a
  by_contra h'
  apply h
  use a
  intro x
  apply le_of_not_gt
  intro h''
  apply h'
  use x

example (h : ¬Monotone f) : ∃ x y, x ≤ y ∧ f y < f x := by
  dsimp [Monotone] at h
  push_neg at h
  apply h

end
