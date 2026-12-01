/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiOuterGeometricCompactification
import SuzukiOuterLocalization
import SuzukiAmbientRank

/-! The fixed subspace and ambient dimension on a single proper pair.
The coefficient field is arbitrary among finite extensions of ℚℓ. -/
noncomputable section
namespace Suzuki.OuterSpace
open AlgebraicGeometry CategoryTheory Ladic Polynomial
open Katz.GaussChartSpecialization
set_option autoImplicit false

variable (n : ℕ) {Ω : Type} [Field Ω] [Algebra (OuterChartField n) Ω] [IsAlgClosed Ω] [CharP Ω 2]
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

abbrev comparison :=
  letI : IsProper (outerResidueStructureMap n) := outerResidueStructureMap_proper n
  letI : Smooth (outerResidueStructureMap n) := outerResidueStructureMap_smooth n hn
  let chosen := selectedOuterChartEquiv n hn
  let charts := outerGeometricSmoothCharts n v extendsValue hn chosen dense
  let reduction := outerGeometricGaussReduction n v extendsValue hn chosen dense
  let models := fun z => outerGeometricChartEquiv n v (extendsValue := extendsValue) hn z (chosen z)
  CanonicalChartSpecializationStatement v (outerGeometricConstants n) (outerGeometricCentre n hn)
    (fun _ => outerGeometricScale n) (OuterGeometricAlgebra n Ω) (OuterSpecialAlgebra n)
    charts reduction models ℓ E J PΩ (outerResidueOpen n) (outerResidueStructureMap n)

set_option maxHeartbeats 400000 in
theorem fixedSubspace
    (localize : OnePunctureLocalization ℓ E) (curveBetti : ArtinSchreierBetti ℓ E)
    (hℓ : ℓ ≠ 2) (identities : CompactIdentity E)
    (compare : comparison n p j hOver v extendsValue dense hn ℓ E) :
    ∃ W : Submodule E (CompactHOne E J), Module.finrank E W = 2 * D n ∧
      ∀ (σ : Ω ≃ₐ[OuterChartField n] Ω), (∀ x, v (σ x) = v x) →
        ∀ y ∈ W, compactHOneAction E (outerGeometricProperPairAut n p j hOver σ) y = y := by
  obtain ⟨loc, ⟨unionIso⟩⟩ := outerResidueLocalization n ℓ E localize
  have betti := outerResidueBetti n ℓ hn hℓ E curveBetti
  have rank := outerResidueCompactHOne_finrank n E unionIso betti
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
    identities (outerResidueOpen n)] at eq
  exact eq.symm

include hn in
theorem compactRank (hℓ : ℓ ≠ 2) (ambient : ReducedWittCompactRank ℓ E) :
    FiniteDimensional E (CompactHOne E J) ∧
      Module.finrank E (CompactHOne E J) = 2 * D n + (e n - 1) := by
  have r := descendedTensorAmbientRank (F := Ω) n hn (secondParameterUnit n ^ D n) ℓ hℓ E ambient
    J PΩ (outerGeometricProperOpen_over n p j hOver)
  exact ⟨r.1, r.2.1⟩

end Suzuki.OuterSpace
