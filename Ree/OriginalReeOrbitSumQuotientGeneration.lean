/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalReeOrbitSumRationalDegree
import Ree.GrossIntermediateDegree
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! The explicit normalized orbit sum generates the full-Ree invariant
field. Both degrees are computed for the original fields; the rational
parameter is. -/
noncomputable section
namespace Ree.RationalEquationField
set_option autoImplicit false

theorem originalReeOrbitSumBase_generates (n : ℕ) :
    IntermediateField.adjoin (LaurentTower.Constants n) {originalReeOrbitSumBase n} =
      reeInvariantInBase n := by
  have hmem : originalReeOrbitSumBase n ∈ reeInvariantInBase n := by
    change algebraMap (Base n) (embeddedField n) (originalReeOrbitSumBase n) ∈
      reeInvariantField n
    rw [originalReeOrbitSumBase_coe]
    exact originalReeOrbitSum_mem_invariants n
  have hfin : 0 < Module.finrank
      (IntermediateField.adjoin (LaurentTower.Constants n) {originalReeOrbitSumBase n})
      (Base n) := by
    rw [originalReeOrbitSumBase_finrank]
    omega
  letI := FiniteDimensional.of_finrank_pos hfin
  exact IntermediateField.eq_of_le_of_finrank_eq'
    (IntermediateField.adjoin_simple_le_iff.mpr hmem)
    ((originalReeOrbitSumBase_finrank n).trans (reeIntermediateField_degree n).symm)

theorem originalReeOrbitSum_generates (n : ℕ) :
    IntermediateField.adjoin (LaurentTower.Constants n) {originalReeOrbitSum n} =
      reeInvariantField n := by
  let f := IsScalarTower.toAlgHom (LaurentTower.Constants n) (Base n) (embeddedField n)
  have hm : (reeInvariantInBase n).map f = reeInvariantField n := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).mp hx
      exact hy
    · intro hx
      obtain ⟨y, hy⟩ := reeInvariantField_mem_base n ⟨x, hx⟩
      apply (IntermediateField.mem_map _).mpr
      refine ⟨y, ?_, hy⟩
      change algebraMap (Base n) (embeddedField n) y ∈ reeInvariantField n
      rw [hy]
      exact hx
  have hg := congrArg (fun F => F.map f) (originalReeOrbitSumBase_generates n)
  rw [IntermediateField.adjoin_map, Set.image_singleton, hm] at hg
  change IntermediateField.adjoin (LaurentTower.Constants n)
    {algebraMap (Base n) (embeddedField n) (originalReeOrbitSumBase n)} = _ at hg
  rw [originalReeOrbitSumBase_coe] at hg
  exact hg

def originalReeOrbitSumRationalEquiv (n : ℕ) :
    RatFunc (LaurentTower.Constants n) ≃ₐ[LaurentTower.Constants n] reeInvariantField n :=
  (RatFunc.algEquivOfTranscendental (originalReeOrbitSum n)
    (originalReeOrbitSum_transcendental n)).trans
      (IntermediateField.equivOfEq (originalReeOrbitSum_generates n))

theorem originalReeOrbitSumRationalEquiv_X (n : ℕ) :
    (originalReeOrbitSumRationalEquiv n RatFunc.X : embeddedField n) =
      originalReeOrbitSum n := by
  change ((RatFunc.algEquivOfTranscendental (originalReeOrbitSum n)
    (originalReeOrbitSum_transcendental n)) RatFunc.X : embeddedField n) = _
  exact RatFunc.algEquivOfTranscendental_X _ _

end Ree.RationalEquationField
