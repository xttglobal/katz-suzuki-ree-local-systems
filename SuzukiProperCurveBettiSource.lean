/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiOuterResidueCohomology
import ReeCohomologyFieldForget
import ReeCohomologyIntegralLocalization
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! The prime-to-characteristic integral Betti theorem for a geometric
curve yields the residue cohomology rank over the coefficient field. Its
coherent genus is computed on the glued structural sheaf. -/
noncomputable section
namespace Suzuki
open CategoryTheory AlgebraicGeometry Ladic Module Polynomial
open Katz.FiniteCoefficients
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] largeCoefficientGlobalCohomology

def structuralGenus {k : Type} [Field k] {P : Scheme} (p : P ⟶ Spec (.of k)) : ℕ := by
  let O := SheafOfModules.unit P.ringCatSheaf
  letI := nativeDerivedCohomologyScalarModule P (schemeGlobalConstants p) O 1
  exact finrank k (((nativeModuleSectionsFunctor P P.ringCatSheaf ⊤).rightDerived 1).obj O)

/-- Integral Betti–genus for a smooth proper integral curve over an
algebraically closed field. A dense affine chart finite and dominant
over the affine line witnesses dimension one. -/
def ProperCurveIntegralBetti (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [NeZero (ℓ : k)]
    {P : Scheme} [AlgebraicGeometry.IsIntegral P]
    (p : P ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    {A : Type} [CommRing A] [Algebra k[X] A] [Module.Finite k[X] A]
    (j : Spec (.of A) ⟶ P) [IsOpenImmersion j],
    DenseRange j → Function.Injective (algebraMap k[X] A) →
    j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap k[X] A).comp C)) →
    Nonempty (Basis (Fin (2 * structuralGenus p)) ℤ_[ℓ] (P.EllAdicCohomology ℓ 1))

theorem outerResidueBettiFromIntegral (n ℓ : ℕ) (hn : 1 ≤ n)
    [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    (betti : ProperCurveIntegralBetti ℓ) :
    finrank E (OuterResidueLocalHOne n E) =
      2 * finrank GeometricConstants
        (QuadraticNativeStructureDerivedCohomology (K := GeometricConstants) n 1) := by
  letI : CharZero E := Algebra.charZero_of_charZero ℚ_[ℓ] E
  letI : Algebra ℤ_[ℓ] E := ((algebraMap ℚ_[ℓ] E).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])).toAlgebra
  letI : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E := IsScalarTower.of_algebraMap_eq' rfl
  let p := quadraticGluedCurveStructureMap (K := GeometricConstants) n
  let j := quadraticGluedAffineInclusion (K := GeometricConstants) n
  letI := quadraticGluedCurve_integral (K := GeometricConstants) n
  letI : IsProper p := quadraticGluedCurveStructureMap_isProper n
  letI : Smooth p := quadraticGluedCurveStructureMap_smooth n hn
  letI : IsOpenImmersion j := quadraticGluedAffineInclusion_isOpenImmersion n
  obtain ⟨b⟩ := betti p j (quadraticGluedAffineInclusion_denseRange n)
    (asAlgebra_base_injective _) (quadraticGluedAffineInclusion_over n)
  let native := continuousFieldUnitModuleCohomologyEquiv (quadraticGluedCurve (K := GeometricConstants) n) E 1
  letI : CompactSpace (quadraticGluedCurve (K := GeometricConstants) n) :=
    QuasiCompact.compactSpace_of_compactSpace p
  letI : QuasiSeparatedSpace (quadraticGluedCurve (K := GeometricConstants) n) :=
    quasiSeparatedSpace_of_quasiSeparated p
  let rational := LinearEquiv.ofBijective _ (quotientExactHOneComparisonBijective
    (quadraticGluedCurve (K := GeometricConstants) n) ℓ)
  let compare : E ⊗[ℤ_[ℓ]] (quadraticGluedCurve (K := GeometricConstants) n).EllAdicCohomology ℓ 1
      ≃ₗ[E] ContinuousFieldCohomology _ E 1 :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[ℓ] ℚ_[ℓ] E E _).symm ≪≫ₗ
      rational.baseChange ℚ_[ℓ] E _ _ ≪≫ₗ
      continuousFiniteCoefficientEquiv _ ℓ E 1
  let v := native ≪≫ₗ compare.symm
  let B := (b.baseChange E).map v.symm
  exact (finrank_eq_card_basis B).trans (Fintype.card_fin _)

end Suzuki
