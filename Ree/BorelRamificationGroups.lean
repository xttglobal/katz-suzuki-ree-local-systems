/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentRamificationGroups
public import Ree.LaurentBorelGroup
public import Ree.WildEndInvariants

@[expose] public noncomputable section

/-! The all-integral lower ramification groups are transported through the
constructed Laurent Galois equivalence. Their positive levels are exactly
P, Q, Z and the identity, with proved breaks 1, 3h+1 and q+3h+1. This
supplies the subgroup identifications for the End-invariant dimensions.
These are the classical Hansen–Pedersen groups.
-/

namespace Ree

open scoped Classical

def borelLowerRamificationGroup (n i : ℕ) : Subgroup (BorelGroup n) :=
  (LaurentTower.lowerRamificationGroup n i).comap
    (LaurentTower.borelGaloisEquiv n).toMonoidHom

private theorem borel_lower_parameter_iff (n i : ℕ) (g : BorelGroup n) :
    g ∈ borelLowerRamificationGroup n i ↔
      LaurentTower.coordinateAutomorphism n (g.right, g.left.A, g.left.B, g.left.C) ∈
        LaurentTower.lowerRamificationGroup n i := by
  have he : LaurentTower.coordinateAutomorphism n
      (g.right, g.left.A, g.left.B, g.left.C) =
      (LaurentTower.borelGaloisEquiv n g)⁻¹ := by
    rw [← map_inv]
    change _ = LaurentTower.coordinateAutomorphism n
      (LaurentTower.borelParameters n ((g⁻¹)⁻¹))
    rw [inv_inv]
    rfl
  rw [he, Subgroup.inv_mem_iff]
  rfl

theorem borelLowerRamificationGroup_membership (n i : ℕ) (hi : 1 ≤ i)
    (g : BorelGroup n) :
    g ∈ borelLowerRamificationGroup n i ↔
      g.right = 1 ∧ (i ≤ 1 ∨ g.left.A = 0 ∧
        (i ≤ 3*h n+1 ∨ g.left.B = 0 ∧ (i ≤ q n+3*h n+1 ∨ g.left.C = 0))) := by
  by_cases hg : g = 1
  · subst g
    simp [borelLowerRamificationGroup]
  rw [borel_lower_parameter_iff]
  by_cases ht : g.right = 1
  · have hne : g.left.A ≠ 0 ∨ g.left.B ≠ 0 ∨ g.left.C ≠ 0 := by
      by_contra! hz
      apply hg
      exact SemidirectProduct.ext (ThreeGroup.ext hz.1 hz.2.1 hz.2.2) ht
    rw [ht]
    change LaurentTower.wildAutomorphism n g.left.A g.left.B g.left.C ∈
      LaurentTower.lowerRamificationGroup n i ↔ _
    rw [LaurentTower.wild_mem_lowerRamificationGroup_iff n i _ _ _ hne]
    by_cases ha : g.left.A = 0
    · by_cases hb : g.left.B = 0
      · have hc : g.left.C ≠ 0 := by simpa [ha, hb] using hne
        simp only [ht, ha, hb, hc, ne_eq, not_true_eq_false, if_false,
          true_and, or_false, and_self]
        have := h_pos n
        have := q_pos n
        omega
      · simp only [ht, ha, hb, ne_eq, not_true_eq_false, not_false_eq_true,
          if_false, if_true, true_and, false_and, or_false, and_self]
        have := h_pos n
        omega
    · simp only [ht, ha, ne_eq, not_false_eq_true, if_true, false_and, or_false,
        true_and, and_self]
      omega
  · rw [LaurentTower.tame_parameter_mem_lowerRamificationGroup_iff n i _ _ _ _ ht]
    simp [ht, show i ≠ 0 by omega]

private theorem mem_wild_range (n : ℕ) (g : BorelGroup n) :
    g ∈ (borelWild n).range ↔ g.right = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro ht
    exact ⟨g.left, SemidirectProduct.ext rfl ht.symm⟩

private theorem mem_abelian_range (n : ℕ) (g : BorelGroup n) :
    g ∈ (borelAbelianMap n).range ↔ g.right = 1 ∧ g.left.A = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨ht, ha⟩
    refine ⟨Multiplicative.ofAdd (g.left.B, g.left.C), ?_⟩
    exact SemidirectProduct.ext (ThreeGroup.ext ha.symm rfl rfl) ht.symm

private theorem mem_central_range (n : ℕ) (g : BorelGroup n) :
    g ∈ (borelCentral n).range ↔ g.right = 1 ∧ g.left.A = 0 ∧ g.left.B = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨ht, ha, hb⟩
    refine ⟨Multiplicative.ofAdd g.left.C, ?_⟩
    exact SemidirectProduct.ext (ThreeGroup.ext ha.symm hb.symm rfl) ht.symm

theorem borelLowerRamificationGroup_one (n : ℕ) :
    borelLowerRamificationGroup n 1 = (borelWild n).range := by
  ext g
  rw [borelLowerRamificationGroup_membership n 1 le_rfl, mem_wild_range]
  simp

theorem borelLowerRamificationGroup_abelian (n i : ℕ)
    (hi : 2 ≤ i) (hi' : i ≤ 3*h n+1) :
    borelLowerRamificationGroup n i = (borelAbelianMap n).range := by
  ext g
  rw [borelLowerRamificationGroup_membership n i (by omega), mem_abelian_range]
  simp [show ¬ i ≤ 1 by omega, hi']

theorem borelLowerRamificationGroup_central (n i : ℕ)
    (hi : 3*h n+2 ≤ i) (hi' : i ≤ q n+3*h n+1) :
    borelLowerRamificationGroup n i = (borelCentral n).range := by
  have h1 : ¬ i ≤ 1 := by have := h_pos n; omega
  ext g
  rw [borelLowerRamificationGroup_membership n i (by omega), mem_central_range]
  simp [h1, show ¬ i ≤ 3*h n+1 by omega, hi']

theorem borelLowerRamificationGroup_trivial (n i : ℕ) (hi : q n+3*h n+2 ≤ i) :
    borelLowerRamificationGroup n i = ⊥ := by
  have h1 : ¬ i ≤ 1 := by have := h_pos n; omega
  have h2 : ¬ i ≤ 3*h n+1 := by omega
  have h3 : ¬ i ≤ q n+3*h n+1 := by omega
  ext g
  rw [borelLowerRamificationGroup_membership n i (by omega), Subgroup.mem_bot]
  simp only [h1, h2, h3, false_or]
  constructor
  · rintro ⟨ht, ha, hb, hc⟩
    exact SemidirectProduct.ext (ThreeGroup.ext ha hb hc) ht
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩

end Ree
