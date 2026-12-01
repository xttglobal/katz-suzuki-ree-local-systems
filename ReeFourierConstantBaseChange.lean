/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.UnitDescendedOpenParameterPullback
import Ree.FourierCoefficientSheaf
import Ladic.AffineLineCoefficientWeaklyEtaleBaseChange
import Ladic.AffineLineBaseChange
import Ladic.WeaklyEtaleCancellation
import Ladic.WeaklyEtaleField
import Ladic.WeaklyEtaleRingHom

/-! Change of the coefficient field of the original Ree Fourier
family. The cubic phase, quadratic character, extension by zero and
specified first higher direct image are all transported on their
original schemes. -/
noncomputable section
namespace Ree
open CategoryTheory AlgebraicGeometry Ladic Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
variable {k L : Type} [CommRing k] [Nontrivial k] [CharP k 3]
  [CommRing L] [Nontrivial L] [CharP L 3] (φ : k →+* L)
local notation "ψ" => Polynomial.mapRingHom φ
local notation "i" => unitDescendedParameterMorphism ψ
local notation "j" => unitDescendedAffineParameterMorphism ψ
variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "T" => primeCoefficientField 3 ℓ

theorem fourierPhase_changeConstants (n : ℕ) :
    (fourierPhase (K := k) n).map ψ = fourierPhase (K := L) n := by
  simp [fourierPhase, katzPoly, phasePoly]

def fourierTensor_changeConstants (n : ℕ) :
    (largeCoefficientPullback T i).obj (fourierTensorFamilySheaf (K := k) ℓ n) ≅
      fourierTensorFamilySheaf (K := L) ℓ n := by
  letI : Algebra (LaurentPolynomial k[X]) (LaurentPolynomial L[X]) :=
    (unitDescendedParameterMap ψ).toAlgebra
  have quad := quadraticKummerLadicSheaf_pullbackIso
    (A := LaurentPolynomial k[X]) (B := LaurentPolynomial L[X]) ℓ (multiplicativeCoordinate k[X])
  change pullbackLiftedCoefficientModule T i (quadraticInputSheaf k[X] ℓ) ≅
    liftCoefficientModule (quadraticKummerLadicSheaf ℓ
      (Units.map (unitDescendedParameterMap ψ).toMonoidHom (multiplicativeCoordinate k[X]))) at quad
  rw [unitDescendedParameterMap_coordinate] at quad
  have cubic := primeASLadicSheaf_pullbackIso 3 (A := LaurentPolynomial k[X]) (B := LaurentPolynomial L[X]) ℓ
    (Polynomial.toLaurent (fourierPhase (K := k) n))
  change pullbackLiftedCoefficientModule T i (fourierCubicLaurentSheaf ℓ n) ≅
    liftCoefficientModule (primeASLadicSheaf 3 ℓ (unitDescendedParameterMap ψ
      (Polynomial.toLaurent (fourierPhase (K := k) n)))) at cubic
  rw [unitDescendedParameterMap_toLaurent, fourierPhase_changeConstants] at cubic
  exact coefficientTensorPullbackIso T i _ _
    (quadraticInputSheaf_isLisse k[X] ℓ) (primeASLadicSheaf_isLisse 3 ℓ _) ≪≫
    moduleTensorIso (R := coefficientCommRingPresheaf (Spec (.of (LaurentPolynomial L[X])))
      (ULift.{1} T)) quad cubic

def fourierOpenTensor_changeConstants (n : ℕ) :
    (largeCoefficientPullback T j).obj (fourierOpenTensorFamilySheaf (K := k) ℓ n) ≅
      fourierOpenTensorFamilySheaf (K := L) ℓ n :=
  (largeCoefficientOpenExtensionBaseChangeIso T i (multiplicativeLineInclusion L[X])
    (multiplicativeLineInclusion k[X]) j (unitDescendedParameter_multiplicativeLine_isPullback ψ)).app _ ≪≫
    (largeCoefficientOpenExtension T (multiplicativeLineInclusion L[X])).mapIso (fourierTensor_changeConstants φ ℓ n)

def fourierCohomology_changeConstants [WeaklyEtale (Spec.map (CommRingCat.ofHom φ))] (n d : ℕ) :
    (largeCoefficientPullback T (Spec.map (CommRingCat.ofHom ψ))).obj (fourierCoefficientCohomologySheaf (K := k) ℓ n d) ≅
      fourierCoefficientCohomologySheaf (K := L) ℓ n d := by
  letI : WeaklyEtale (Spec.map (CommRingCat.ofHom ψ)) :=
    MorphismProperty.of_isPullback (affineLineBaseChange_isPullback φ).flip inferInstance
  exact (affineLineCoefficientWeaklyEtaleBaseChangeIso T ψ d).app _ ≪≫
    (affineLineCoefficientCohomologyFunctor L[X] T d).mapIso (fourierOpenTensor_changeConstants φ ℓ n)

section Fields
variable {K Ω : Type} [Field K] [CharP K 3] [Field Ω] [CharP Ω 3] [Algebra K Ω]
  [Algebra.IsSeparable K Ω]

def fourierCohomology_separableConstants (n d : ℕ) :
    (largeCoefficientPullback T (Spec.map (CommRingCat.ofHom
      (mapRingHom (algebraMap K Ω))))).obj (fourierCoefficientCohomologySheaf (K := K) ℓ n d) ≅
      fourierCoefficientCohomologySheaf (K := Ω) ℓ n d := by
  letI : WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) :=
    (weaklyEtale_spec_iff _).mpr ((ringHomWeaklyEtale_algebraMap_iff K Ω).mpr
      ((weaklyEtaleField_iff_isSeparable K Ω).mpr inferInstance))
  exact fourierCohomology_changeConstants _ ℓ n d
end Fields
end Ree
