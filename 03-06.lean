import MIL.Common
import Mathlib.Data.Real.Basic

namespace C03S06

def ConvergesTo (s : ℕ → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε

theorem convergesTo_const (a : ℝ) : ConvergesTo (fun _ : ℕ ↦ a) a := by
  intro ε εpos
  use 0
  intro n nge
  rw [sub_self, abs_zero]
  apply εpos

theorem convergesTo_add {s t : ℕ → ℝ} {a b : ℝ} (cs : ConvergesTo s a) (ct : ConvergesTo t b) : ConvergesTo (fun n ↦ s n + t n) (a + b) := by
  intro ε εpos
  dsimp -- this line is not needed but cleans up the goal a bit.
  have ε2pos : 0 < ε / 2 := by linarith
  rcases cs (ε / 2) ε2pos with ⟨Ns, hs⟩
  rcases ct (ε / 2) ε2pos with ⟨Nt, ht⟩
  use max Ns Nt
  intro n
  intro hn
  apply max_le_iff.1 at hn
  calc
    |s n + t n - (a + b)|
    = |(s n - a) + (t n - b)| := by ring
    _ ≤ |s n - a| + |t n - b| := by apply abs_add
    _ < ε / 2 + ε / 2 := by
      have h1 : |s n - a| < ε / 2 := hs n hn.left
      have h2 : |t n - b| < ε / 2 := ht n hn.right
      linarith
    _ = ε := by linarith

theorem convergesTo_mul_const {s : ℕ → ℝ} {a : ℝ} (c : ℝ) (cs : ConvergesTo s a) : ConvergesTo (fun n ↦ c * s n) (c * a) := by
  by_cases h : c = 0
  · convert convergesTo_const 0
    · rw [h]
      ring
    rw [h]
    ring
  have acpos : 0 < |c| := abs_pos.mpr h
  intro ε εpos
  dsimp
  have εpos' : 0 < ε / |c| := by apply div_pos εpos acpos
  rcases cs (ε / |c|) εpos' with ⟨Ns, hs⟩
  use Ns
  intro n hn
  have h : |s n - a| < ε / |c| := hs n hn
  calc
    |c * s n - c * a|
    = |c * (s n - a)| := by ring
    _ = |c| * |s n - a| := by rw [abs_mul]
    _ < |c| * (ε / |c|) := by
      apply mul_lt_mul_of_pos_left h acpos
    _ = ε := by
      field_simp [ne_of_gt acpos]

theorem exists_abs_le_of_convergesTo {s : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) :
    ∃ N b, ∀ n, N ≤ n → |s n| < b := by
  rcases cs 1 zero_lt_one with ⟨N, h⟩
  use N, |a| + 1
  intro n hn
  calc
    |s n| = |s n - a + a| := by ring
    _ ≤ |s n - a| + |a| := by apply abs_add
    _ < 1 + |a| := by
      apply add_lt_add_right (h n hn)
    _ = |a| + 1 := by ring

theorem aux {s t : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) (ct : ConvergesTo t 0) : ConvergesTo (fun n ↦ s n * t n) 0 := by
  intro ε εpos
  dsimp
  rcases exists_abs_le_of_convergesTo cs with ⟨N₀, B, h₀⟩
  have Bpos : 0 < B := lt_of_le_of_lt (abs_nonneg _) (h₀ N₀ (le_refl _))
  have pos₀ : ε / B > 0 := div_pos εpos Bpos
  rcases ct _ pos₀ with ⟨N₁, h₁⟩
  use max N₀ N₁
  intro n hn
  have hn' := max_le_iff.1 hn
  have hsn : |s n| < B := h₀ n hn'.left
  have htn : |t n - 0| < ε / B := h₁ n hn'.right
  have htn' : |t n| < ε / B := by
    simpa [sub_zero] using htn
  calc
    |s n * t n - 0| = |s n * t n| := by simp
    _ = |s n| * |t n| := by rw [abs_mul]
    _ ≤ B * |t n| := by
      apply mul_le_mul_of_nonneg_right (le_of_lt hsn) (abs_nonneg _)
    _ < B * (ε / B) := by
      apply mul_lt_mul_of_pos_left htn' Bpos
    _ = ε := by field_simp [ne_of_gt Bpos]

theorem convergesTo_mul {s t : ℕ → ℝ} {a b : ℝ} (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
    ConvergesTo (fun n ↦ s n * t n) (a * b) := by
  have h₁ : ConvergesTo (fun n ↦ s n * (t n + -b)) 0 := by
    apply aux cs
    convert convergesTo_add ct (convergesTo_const (-b))
    ring
  have := convergesTo_add h₁ (convergesTo_mul_const b cs)
  convert convergesTo_add h₁ (convergesTo_mul_const b cs) using 1
  · ext; ring
  ring

theorem convergesTo_unique {s : ℕ → ℝ} {a b : ℝ} (sa : ConvergesTo s a) (sb : ConvergesTo s b) : a = b := by
  by_contra abne
  have : |a - b| > 0 := by
    obtain hlt | hgt := lt_or_gt_of_ne abne
    have : a - b < 0 := by apply sub_neg_of_lt hlt
    simp [abs_of_neg this, sub_pos.mpr hlt]
    have : a - b > 0 := sub_pos.mpr hgt
    simp [abs_of_pos this, this]
  let ε := |a - b| / 2
  have εpos : ε > 0 := by
    change |a - b| / 2 > 0
    linarith
  rcases sa ε εpos with ⟨Na, hNa⟩
  rcases sb ε εpos with ⟨Nb, hNb⟩
  let N := max Na Nb
  have absa : |s N - a| < ε := by
    apply hNa
    apply le_max_left
  have absb : |s N - b| < ε := by
    apply hNb
    apply le_max_right
  have : |a - b| < |a - b| := by
    calc
      |a - b| = |(a - s N) + (s N - b)| := by ring
      _ ≤ |a - s N| + |s N - b| := by apply abs_add
      _ = |s N - a| + |s N - b| := by rw [abs_sub_comm]
      _ < ε + ε := by apply add_lt_add absa absb
      _ = |a - b| := by ring
  exact lt_irrefl _ this
