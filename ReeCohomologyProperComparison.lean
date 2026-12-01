/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyFieldAction
import ReeGaussianCompactReflection
import GaussChartSpecializationInput
import ReeCohomologyIntegralLocalization

/-! Proper degree-one cohomology with finite extensions of ℚℓ coefficients.
The comparison passes through continuous rational cohomology and then uses
a finite basis of the coefficient field. It intertwines the action on
compact supports with the geometric pullback on integral cohomology. -/
noncomputable section
namespace Katz.FiniteCoefficients
open Ladic AlgebraicGeometry CategoryTheory Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2600
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] largeCoefficientGlobalCohomology

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
  [Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E]
  {k : Type} [Field k] {P : Scheme.{0}} (p : P ⟶ Spec (.of k)) [IsProper p]

private def properRationalHOneEquiv :
    ℚ_[ℓ] ⊗[ℤ_[ℓ]] P.EllAdicCohomology ℓ 1 ≃ₗ[ℚ_[ℓ]] ContinuousRationalCohomology P ℓ 1 := by
  letI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  letI : QuasiSeparatedSpace P := quasiSeparatedSpace_of_quasiSeparated p
  exact LinearEquiv.ofBijective _ (quotientExactHOneComparisonBijective P ℓ)

/-- Scalar extension of integral cohomology on a proper scheme. -/
def properFieldHOneEquiv :
    E ⊗[ℤ_[ℓ]] P.EllAdicCohomology ℓ 1 ≃ₗ[E] ContinuousFieldCohomology P E 1 :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[ℓ] ℚ_[ℓ] E E _).symm ≪≫ₗ
    (properRationalHOneEquiv ℓ p).baseChange ℚ_[ℓ] E _ _ ≪≫ₗ
    continuousFiniteCoefficientEquiv P ℓ E 1

private theorem properFieldHOneEquiv_tmul (a : E) (x : P.EllAdicCohomology ℓ 1) :
    properFieldHOneEquiv ℓ E p (a ⊗ₜ[ℤ_[ℓ]] x) =
    a • continuousFieldInclusionH P ℓ E 1 (integralContinuousRationalCohomologyMap P ℓ 1 x) := by
  change continuousFiniteCoefficientComparisonMap P ℓ E 1
      (a ⊗ₜ[ℚ_[ℓ]] (properRationalHOneEquiv ℓ p) (1 ⊗ₜ[ℤ_[ℓ]] x)) = _
  rw [continuousFiniteCoefficientComparisonMap_tmul]
  have h : properRationalHOneEquiv ℓ p (1 ⊗ₜ[ℤ_[ℓ]] x) =
      integralContinuousRationalCohomologyMap P ℓ 1 x :=
    (continuousRationalCohomologyComparisonMap_tmul P ℓ 1 1 x).trans (one_smul _ _)
  exact congrArg (fun z => a • continuousFieldInclusionH P ℓ E 1 z) h

theorem properFieldHOneEquiv_pullback (e : P ≅ P)
    (x : E ⊗[ℤ_[ℓ]] P.EllAdicCohomology ℓ 1) :
    properFieldHOneEquiv ℓ E p ((ellAdicCohomologyPullbackLinearMap e.hom ℓ 1).baseChange E x) =
      continuousFieldCohomologyPullbackLinearMap e.hom E 1 (properFieldHOneEquiv ℓ E p x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, properFieldHOneEquiv_tmul, properFieldHOneEquiv_tmul]
    have hn := LinearMap.congr_fun (continuousFiniteCoefficientComparisonMap_pullback e.hom E ℓ 1)
      (a ⊗ₜ[ℚ_[ℓ]] integralContinuousRationalCohomologyMap P ℓ 1 x)
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
      continuousFiniteCoefficientComparisonMap_tmul] at hn
    exact (congrArg (fun z => a • continuousFieldInclusionH P ℓ E 1 z)
      (integralContinuousRationalCohomologyMap_pullback e.hom ℓ 1 x)).trans hn

/-- A compactification whose forget-supports map is bijective admits the
canonical coefficient comparison equivariantly for every pair automorphism. -/
theorem smoothProperCompactCoefficientComparison :
    Ree.LaurentTower.SmoothProperCompactCoefficientComparison ℓ E := by
  letI : CharZero E := Algebra.charZero_of_charZero ℚ_[ℓ] E
  intro k _ _ _ U P j _ p _ _ hj
  let native := continuousFieldUnitModuleCohomologyEquiv P E 1
  let compare := properFieldHOneEquiv ℓ E p
  let forget := LinearEquiv.ofBijective (compactToProperHOne E j) hj
  refine ⟨forget ≪≫ₗ native ≪≫ₗ compare.symm, ?_⟩
  intro a _ x
  simp only [LinearEquiv.trans_apply]
  apply compare.injective
  rw [compare.apply_symm_apply]
  have natural := properFieldHOneEquiv_pullback ℓ E p a.proper (compare.symm (native (forget x)))
  rw [show compare ((ellAdicCohomologyPullbackLinearMap a.proper.hom ℓ 1).baseChange E
      (compare.symm (native (forget x)))) = _ from natural, compare.apply_symm_apply]
  have hn := LinearMap.congr_fun (compactToProperHOne_naturality E a) x
  change compactToProperHOne E j (compactHOneAction E a x) = _ at hn
  change native (compactToProperHOne E j (compactHOneAction E a x)) = _
  rw [hn]
  exact nativeFieldForward_geometricPullback a.proper E 1 (forget x)

end Katz.FiniteCoefficients
