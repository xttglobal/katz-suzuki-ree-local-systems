/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyExcisionAction
import ReeCohomologyCompactExcision

/-! The compact-support localization sequence is proved for the continuous
coefficient sheaf on the pro-étale site. No base-change or excision
theorem is required as an external assumption. -/
noncomputable section
namespace Katz.FiniteBoundary
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
open Katz.GaussChartSpecialization
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 950000
set_option maxRecDepth 3800
attribute [local irreducible] largeCoefficientGlobalCohomology coefficientGlobalCohomologyBoundaryLinearMap compactHOneAction

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E]
  [FiniteDimensional ℚ_[ℓ] E]

theorem compactExcision : CompactExcision ℓ E where
  exactSequence := by
    letI : CharZero E := ⟨fun a b h => Nat.cast_injective (R := ℚ_[ℓ]) ((algebraMap ℚ_[ℓ] E).injective (by simpa using h))⟩
    intro K _ _ _ W V P Z i _ j _ p _ z _ proper hc
    let q := z ≫ j
    letI : IsProper (q ≫ p) := by simpa only [q,Category.assoc] using proper
    letI : IsProper q := IsProper.of_comp q p
    letI : IsClosedImmersion (z ≫ j) := IsClosedImmersion.of_isPreimmersion q q.isClosedMap.isClosed_range
    letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
    letI := closedPushforward_preservesHomology E q
    letI := closedPushforward_preservesInjectiveObjects E q
    let S := relativeClosedSequence E i j z hc
    let hS := relativeClosedSequence_shortExact E i j z hc
    let A := SheafOfModules.unit (largeCoefficientRing Z E)
    let h (n : ℕ) := ((coefficientPushforwardGlobalCohomologyIso E q n).app A).toLinearEquiv
    let δ := coefficientGlobalCohomologyBoundaryLinearMap E P S hS 0
    let g := ((largeCoefficientGlobalCohomology E P 1).map S.g).hom
    refine ⟨δ.comp (h 0).symm.toLinearMap, (h 1).toLinearMap.comp g, ?_, ?_, ?_⟩
    · rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top]
      have hδ : (δ : _ → _) = (coefficientGlobalCohomologyBoundary E P S hS 0 : _ → _) :=
        funext (coefficientGlobalCohomologyBoundaryLinearMap_apply E P S hS 0)
      symm
      apply LinearMap.exact_iff.mp
      exact hδ.symm ▸ coefficientGlobalCohomology_exact_at_boundary E P S hS 0
    · have eq : LinearMap.ker ((h 1).toLinearMap.comp g) = LinearMap.ker g := by
        ext y
        exact (h 1).map_eq_zero_iff
      rw [eq]
      symm
      apply LinearMap.exact_iff.mp
      exact coefficientGlobalCohomology_exact_at_middle E P S hS 1
    · intro a b eq _ fixed y
      let x : (largeCoefficientGlobalCohomology E P 0).obj S.X₃ := (h 0).symm y
      change compactHOneAction E a (δ x) = δ x
      dsimp only [δ,hS,S] 
      exact relativeConnecting_fixed E i j z hc a b eq fixed x

theorem finiteBoundaryLocalization_native :
    Ree.FourierGrossStalk.FiniteBoundaryLocalization ℓ E :=
  finiteBoundaryLocalization ℓ E (compactExcision ℓ E)

end Katz.FiniteBoundary
