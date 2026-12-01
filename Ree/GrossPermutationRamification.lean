/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixMarkedPermutationFacts
public import Ree.MarkedLowerRamification
public import Ladic.PermutationFunctionInvariants

/-! The lower ramification groups act on the marked orbit, using its
proved Borel-coset coordinates. Invariant dimensions below are dimensions
of Representation.invariants, not assigned numbers. The filtration is
classical Hansen–Pedersen, recalled by Çakçak–Özbudak. The comparison of
the resulting permutation sum with a different exponent is a separate
theorem, not asserted here. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

def reeLowerCosetHom (n i : ℕ) : markedLowerRamificationGroup n i →* ReeMatrixGroup n :=
  (matrixGroupBorel n).comp (markedLowerRamificationGroup n i).subtype

instance (priority := low) reeLowerCosetAction (n i : ℕ) :
    MulAction (markedLowerRamificationGroup n i) (MatrixMarkedCosets n) :=
  MulAction.compHom (MatrixMarkedCosets n) (reeLowerCosetHom n i)

def reeLowerPermutation (n i : ℕ) :
    Representation ℚ (markedLowerRamificationGroup n i) (MatrixMarkedCosets n → ℚ) :=
  Ladic.permutationFunctions ℚ (markedLowerRamificationGroup n i) (MatrixMarkedCosets n)

theorem reeLowerPermutation_restrict (n i : ℕ) :
    reeLowerPermutation n i =
      (Ladic.permutationFunctions ℚ (ReeMatrixGroup n) (MatrixMarkedCosets n)).comp
        (reeLowerCosetHom n i) := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro f
  funext x
  change f (reeLowerCosetHom n i g⁻¹ • x) = f ((reeLowerCosetHom n i g)⁻¹ • x)
  rw [map_inv]

theorem reeLowerCoset_fixedBy_card (n i : ℕ) (hi : 1 ≤ i)
    (g : markedLowerRamificationGroup n i) (hg : g ≠ 1) :
    Nat.card (MulAction.fixedBy (MatrixMarkedCosets n) g) = 1 := by
  have ht := ((markedLowerRamificationGroup_membership n i hi g.val).mp g.property).1
  let u := g.val.left
  have hu : borelWild n u = g.val := SemidirectProduct.ext rfl ht.symm
  have hu1 : u ≠ 1 := by
    intro he
    apply hg
    apply Subtype.ext
    exact hu.symm.trans (he ▸ (borelWild n).map_one)
  have hfix (c : MatrixMarkedCosets n) :
      g • c = c ↔ c = ((1 : ReeMatrixGroup n) : MatrixMarkedCosets n) := by
    change matrixGroupBorel n g.val • c = c ↔ _
    rw [← hu]
    exact matrixMarkedCosets_wild_fixed_iff n u hu1 c
  apply Nat.card_eq_one_iff_exists.mpr
  exact ⟨⟨((1 : ReeMatrixGroup n) : MatrixMarkedCosets n), (hfix _).mpr rfl⟩,
    fun x => Subtype.ext ((hfix x.val).mp x.property)⟩

theorem reeLowerPermutation_invariants_mul_card (n i : ℕ) (hi : 1 ≤ i) :
    Module.finrank ℚ (reeLowerPermutation n i).invariants *
      Nat.card (markedLowerRamificationGroup n i) =
        q n ^ 3 + Nat.card (markedLowerRamificationGroup n i) := by
  rw [reeLowerPermutation, Ladic.permutationFunctions_invariants_finrank,
    Ladic.orbit_card_mul_of_unique_nonidentity_fixed _ _ (reeLowerCoset_fixedBy_card n i hi),
    matrixMarkedCosets_card]
  have hp : 0 < Nat.card (markedLowerRamificationGroup n i) := Nat.card_pos
  omega

theorem reeLowerPermutation_invariants_finrank (n i : ℕ)
    (hi : 1 ≤ i) (hi' : i ≤ q n + 3*h n + 1) :
    Module.finrank ℚ (reeLowerPermutation n i).invariants =
      if i ≤ 1 then 2 else if i ≤ 3*h n + 1 then q n + 1 else q n ^ 2 + 1 := by
  have hm := reeLowerPermutation_invariants_mul_card n i hi
  rw [markedLowerRamificationGroup_card n i hi hi'] at hm
  by_cases h1 : i ≤ 1
  · simp only [h1, if_true] at hm ⊢
    apply Nat.eq_of_mul_eq_mul_right (pow_pos (q_pos n) 3)
    rw [hm]
    ring
  · by_cases h2 : i ≤ 3*h n + 1
    · simp only [h1, h2, if_false, if_true] at hm ⊢
      apply Nat.eq_of_mul_eq_mul_right (pow_pos (q_pos n) 2)
      rw [hm]
      ring
    · simp only [h1, h2, if_false] at hm ⊢
      apply Nat.eq_of_mul_eq_mul_right (q_pos n)
      rw [hm]
      ring

end Ree.RationalEquationField
