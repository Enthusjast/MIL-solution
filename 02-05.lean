import MIL.Common
import Mathlib.Topology.MetricSpace.Basic

section
variable {α : Type*} [Lattice α]
variable (x y z : α)

example : x ⊓ y = y ⊓ x := by
  apply le_antisymm
  apply le_inf
  apply inf_le_right
  apply inf_le_left
  apply le_inf
  apply inf_le_right
  apply inf_le_left

example : x ⊓ y ⊓ z = x ⊓ (y ⊓ z) := by
  apply le_antisymm
  apply le_inf
  apply le_trans (inf_le_left) (inf_le_left)
  apply le_inf
  apply le_trans (inf_le_left) (inf_le_right)
  apply inf_le_right
  apply le_inf
  apply le_inf
  apply inf_le_left
  apply le_trans (inf_le_right) (inf_le_left)
  apply le_trans (inf_le_right) (inf_le_right)

example : x ⊔ y = y ⊔ x := by
  apply le_antisymm
  apply sup_le
  apply le_sup_right
  apply le_sup_left
  apply sup_le
  apply le_sup_right
  apply le_sup_left

example : x ⊔ y ⊔ z = x ⊔ (y ⊔ z) := by
  apply le_antisymm
  apply sup_le
  apply sup_le
  apply le_sup_left
  apply le_trans (le_sup_left) (le_sup_right)
  apply le_trans (le_sup_right) (le_sup_right)
  apply sup_le
  apply le_trans (le_sup_left) (le_sup_left)
  apply sup_le
  apply le_trans (le_sup_right) (le_sup_left)
  apply le_sup_right

theorem absorb1 : x ⊓ (x ⊔ y) = x := by
  apply le_antisymm
  apply inf_le_left
  apply le_inf
  apply le_refl
  apply le_sup_left

theorem absorb2 : x ⊔ x ⊓ y = x := by
  apply le_antisymm
  apply sup_le
  apply le_refl
  apply inf_le_left
  apply le_sup_left

end

section
variable {α : Type*} [Lattice α]
variable (a b c : α)

example (h : ∀ x y z : α, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) : a ⊔ b ⊓ c = (a ⊔ b) ⊓ (a ⊔ c) := by
  symm
  calc
    (a ⊔ b) ⊓ (a ⊔ c)
      = ((a ⊔ b) ⊓ a) ⊔ ((a ⊔ b) ⊓ c) := by rw [h]
    _ = (a ⊓ (a ⊔ b)) ⊔ ((a ⊔ b) ⊓ c) := by rw [inf_comm]
    _ = a ⊔ ((a ⊔ b) ⊓ c) := by rw [inf_sup_self]
    _ = a ⊔ ((c ⊓ (a ⊔ b))) := by rw [inf_comm]
    _ = a ⊔ (c ⊓ a ⊔ c ⊓ b) := by rw [h]
    _ = (a ⊔ (c ⊓ a)) ⊔ (c ⊓ b) := by rw [sup_assoc]
    _ = a ⊔ (a ⊓ c) ⊔ (c ⊓ b) := by rw [inf_comm]
    _ = a ⊔ (c ⊓ b) := by rw [sup_inf_self]
    _ = a ⊔ (b ⊓ c) := by rw [inf_comm]

example (h : ∀ x y z : α, x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z)) : a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c := by
  symm
  calc
    (a ⊓ b) ⊔ (a ⊓ c)
      = ((a ⊓ b) ⊔ a) ⊓ ((a ⊓ b) ⊔ c) := by rw [h]
    _ = (a ⊔ (a ⊓ b)) ⊓ ((a ⊓ b) ⊔ c) := by rw [sup_comm]
    _ = a ⊓ ((a ⊓ b) ⊔ c) := by rw [sup_inf_self]
    _ = a ⊓ (c ⊔ (a ⊓ b)) := by rw [sup_comm]
    _ = a ⊓ ((c ⊔ a) ⊓ (c ⊔ b)) := by rw [h]
    _ = a ⊓ (c ⊔ a) ⊓ (c ⊔ b) := by rw [inf_assoc]
    _ = a ⊓ (a ⊔ c) ⊓ (c ⊔ b) := by rw [sup_comm]
    _ = a ⊓ (c ⊔ b) := by rw [inf_sup_self]
    _ = a ⊓ (b ⊔ c) := by rw [sup_comm]

end

section
variable {R : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
variable (a b c : R)

example (h : a ≤ b) : 0 ≤ b - a := by
  rw [← add_neg_cancel a]
  rw [sub_eq_add_neg]
  exact add_le_add_right h (-a)

example (h: 0 ≤ b - a) : a ≤ b := by
  rw [← add_neg_cancel a] at h
  rw [sub_eq_add_neg] at h
  exact le_of_add_le_add_right h

example (h : a ≤ b) (h' : 0 ≤ c) : a * c ≤ b * c := by
  exact mul_le_mul_of_nonneg_right h h'

end

section
variable {X : Type*} [MetricSpace X]
variable (x y z : X)

example (x y : X) : 0 ≤ dist x y := by
  have h : 0 ≤ dist x y + dist y x := by
    rw [← dist_self x]
    exact dist_triangle x y x
  nth_rw 2 [dist_comm] at h
  linarith

end
