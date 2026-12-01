/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiFixedOuterSpace
import SuzukiProperCurveBettiSource
import SuzukiOnePunctureSource
import SuzukiCompactIdentitySource

/-! Fixed vectors from the one-punctured residue components and their coherent genera. -/
noncomputable section
namespace Suzuki.OuterSpace
open AlgebraicGeometry CategoryTheory Ladic Polynomial
open Katz.GaussChartSpecialization
set_option autoImplicit false

variable (n : ℕ) {Ω : Type} [Field Ω] [Algebra (OuterChartField n) Ω] [IsAlgClosed Ω]
  {P : Scheme} (p : P ⟶ Spec (.of (OuterChartField n))) [IsProper p]
  (j : Spec (.of (OuterOriginalAlgebra n)) ⟶ P) [IsOpenImmersion j]
  (hOver : j ≫ p = outerAffineStructure n)
  (v : Valuation Ω NNReal) [v.IsNontrivial] [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
  (extendsValue : ∀ x, v (algebraMap (OuterChartField n) Ω x) = originalSuzukiSecondRealValuation n x)
  (dense : Dense {x : WithAbs (valuationRealAbsoluteValue v) | IsAlgebraic (OuterChartField n) x.ofAbs})
  (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)]
  (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
local notation "J" => outerGeometricProperOpen n (Ω := Ω) p j hOver
local notation "PΩ" => outerGeometricProperStructure n (Ω := Ω) p

set_option maxHeartbeats 400000 in
theorem fixedSubspaceFromIntegralBetti
    (betti : ProperCurveIntegralBetti ℓ)
    (compare : comparison n p j hOver v extendsValue dense hn ℓ E) :
    ∃ W : Submodule E (CompactHOne E J), Module.finrank E W = 2 * D n ∧
      ∀ (σ : Ω ≃ₐ[OuterChartField n] Ω), (∀ x, v (σ x) = v x) →
        ∀ y ∈ W, compactHOneAction E (outerGeometricProperPairAut n p j hOver σ) y = y := by
  obtain ⟨loc, ⟨unionIso⟩⟩ := outerResidueLocalization n ℓ E (onePunctureLocalization ℓ E)
  have rank := outerResidueCompactHOne_finrank n E unionIso (outerResidueBettiFromIntegral n ℓ hn E betti)
  obtain ⟨s, hs, natural⟩ := outerGeometricSpecialization_overM n hn v extendsValue dense
    (selectedOuterChartEquiv n hn) ℓ E J PΩ (outerGeometricProperOpen_over n p j hOver) loc compare
  refine ⟨LinearMap.range s, (LinearMap.finrank_range_of_inj hs).trans rank, ?_⟩
  intro σ isometry
  rintro _ ⟨x, rfl⟩
  have h := natural σ.toRingEquiv isometry σ.commutes (outerGeometricProperPairAut n p j hOver σ)
    (outerGeometricProperPairAut_affine n p j hOver σ)
  have eq := DFunLike.congr_fun h x
  change s (compactHOneAction E (outerResidueIdentity n) x) = _ at eq
  rw [show compactHOneAction E (outerResidueIdentity n) = LinearMap.id from
    CompactIdentityProof.compactIdentity E (outerResidueOpen n)] at eq
  exact eq.symm

end Suzuki.OuterSpace
