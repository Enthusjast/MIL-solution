import MIL.Common
import Mathlib.Data.Real.Basic

namespace C03S01

theorem my_lemma : ∀ x y ε : ℝ, 0 < ε → ε ≤ 1 → |x| < ε → |y| < ε → |x * y| < ε := by
  intro x y ε
  intro h1 h2 h3 h4
  rw [abs_mul]
  calc
    |x| * |y| < ε * ε := by
      apply mul_lt_mul'' h3 h4 (abs_nonneg x) (abs_nonneg y)
    _ ≤  ε := by
      nth_rw 3 [← mul_one ε]
      apply mul_le_mul (le_refl ε) h2 (le_of_lt h1) (le_of_lt h1)

theorem my_lemma2 : ∀ {x y ε : ℝ}, 0 < ε → ε ≤ 1 → |x| < ε → |y| < ε → |x * y| < ε := by
  intro x y ε
  intro h1 h2 h3 h4
  exact my_lemma x y ε h1 h2 h3 h4

theorem my_lemma3 : ∀ {x y ε : ℝ}, 0 < ε → ε ≤ 1 → |x| < ε → |y| < ε → |x * y| < ε := by
  intro x y ε epos ele1 xlt ylt
  exact my_lemma x y ε epos ele1 xlt ylt

theorem my_lemma4 : ∀ {x y ε : ℝ}, 0 < ε → ε ≤ 1 → |x| < ε → |y| < ε → |x * y| < ε := by
  intro x y ε epos ele1 xlt ylt
  calc
    |x * y| = |x| * |y| := by
      rw [abs_mul]
    _ ≤ |x| * ε := by
      exact mul_le_mul_of_nonneg_left (le_of_lt ylt) (abs_nonneg x)
    _ < 1 * ε := by
      exact mul_lt_mul_of_pos_right (lt_of_lt_of_le xlt ele1) epos
    _ = ε := by
      rw [one_mul]

def FnUb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, f x ≤ a

def FnLb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, a ≤ f x

section
variable (f g : ℝ → ℝ) (a b : ℝ)

example (hfa : FnLb f a) (hgb : FnLb g b) : FnLb (fun x ↦ f x + g x) (a + b) := by
  intro x
  dsimp
  apply add_le_add
  apply hfa
  apply hgb

example (nnf : FnLb f 0) (nng : FnLb g 0) : FnLb (fun x ↦ f x * g x) 0 := by
  intro x
  dsimp
  apply mul_nonneg
  apply nnf
  apply nng

example (hfa : FnUb f a) (hgb : FnUb g b) (nng : FnLb g 0) (nna : 0 ≤ a) : FnUb (fun x ↦ f x * g x) (a * b) := by
  intro x
  dsimp
  apply mul_le_mul
  apply hfa
  apply hgb
  apply nng
  apply nna

end

section
variable (f g : ℝ → ℝ)

example {c : ℝ} (mf : Monotone f) (nnc : 0 ≤ c) : Monotone fun x ↦ c * f x := by
  intro x y
  intro hxy
  dsimp
  apply mul_le_mul_of_nonneg_left
  apply mf
  apply hxy
  apply nnc

example (mf : Monotone f) (mg : Monotone g) : Monotone fun x ↦ f (g x) := by
  intro x y
  intro hxy
  dsimp
  apply mf
  apply mg
  apply hxy

def FnEven (f : ℝ → ℝ) : Prop :=
  ∀ x, f x = f (-x)

def FnOdd (f : ℝ → ℝ) : Prop :=
  ∀ x, f x = -f (-x)

example (of : FnOdd f) (og : FnOdd g) : FnEven fun x ↦ f x * g x := by
  intro x
  dsimp
  calc
    f x * g x = -f (-x) * -g (-x) := by
      rw [of x, og x]
    _ = f (-x) * g (-x) := by
      linarith

example (ef : FnEven f) (og : FnOdd g) : FnOdd fun x ↦ f x * g x := by
  intro x
  dsimp
  calc
    f x * g x = f (-x) * -g (-x) := by
      rw [ef x, og x]
    _ = -(f (-x) * g (-x)) := by
      linarith

example (ef : FnEven f) (og : FnOdd g) : FnEven fun x ↦ f (g x) := by
  intro x
  dsimp
  rw [og]
  rw [ef]
  rw [neg_neg]

end

section

variable {α : Type*} (r s t : Set α)

theorem Subset.trans : r ⊆ s → s ⊆ t → r ⊆ t := by
  intro h1 h2
  intro x
  intro h
  apply h1 at h
  apply h2 at h
  exact h

end

section
variable {α : Type*} [PartialOrder α]
variable (s : Set α) (a b : α)

def SetUb (s : Set α) (a : α) :=
  ∀ x, x ∈ s → x ≤ a

example (h : SetUb s a) (h' : a ≤ b) : SetUb s b := by
  intro x
  intro hx
  apply h at hx
  apply le_trans hx h'

end

section

open Function

example {c : ℝ} (h : c ≠ 0) : Injective fun x ↦ c * x := by
  intro x y
  intro hxy
  dsimp at hxy
  apply mul_left_cancel₀ at hxy
  exact hxy
  exact h

variable {α : Type*} {β : Type*} {γ : Type*}
variable {g : β → γ} {f : α → β}

example (injg : Injective g) (injf : Injective f) : Injective fun x ↦ g (f x) := by
  intro x y
  intro h
  dsimp at h
  apply injg at h
  apply injf at h
  exact h

end
