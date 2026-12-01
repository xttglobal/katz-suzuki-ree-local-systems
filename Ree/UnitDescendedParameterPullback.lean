/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.UnitFourierDescent

/-! Coefficient-parameter pullback for both factors of the descended Ree
integrand. The integration coordinate stays fixed, while the original unit
parameter is mapped by the specified ring homomorphism. This compares the
character sheaves by their original torsors; it supplies no derived
parameter exchange, normalized rank or Gross identification. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial CategoryTheory AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {A B : Type} [CommRing A] [Nontrivial A] [CharP A 3]
  [CommRing B] [Nontrivial B] [CharP B 3] (φ : A →+* B)

def unitDescendedParameterMap : LaurentPolynomial A →+* LaurentPolynomial B :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp φ) (multiplicativeCoordinate B)

def unitDescendedParameterMorphism :
    Spec (.of (LaurentPolynomial B)) ⟶ Spec (.of (LaurentPolynomial A)) :=
  Spec.map (CommRingCat.ofHom (unitDescendedParameterMap φ))

theorem unitDescendedParameterMap_coordinate :
    Units.map (unitDescendedParameterMap φ).toMonoidHom (multiplicativeCoordinate A) =
      multiplicativeCoordinate B := by
  apply Units.ext
  change LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp φ)
    (multiplicativeCoordinate B) (LaurentPolynomial.T (1 : ℤ)) = _
  simpa only [Nat.cast_one, pow_one] using LaurentPolynomial.eval₂_T_n
    (LaurentPolynomial.C.comp φ) (multiplicativeCoordinate B) 1

theorem unitDescendedParameterMap_constant (u : Aˣ) :
    Units.map (unitDescendedParameterMap φ).toMonoidHom (unitLaurentConstant u) =
      unitLaurentConstant (Units.map φ.toMonoidHom u) := by
  apply Units.ext
  exact LaurentPolynomial.eval₂_C _ _ (u : A)

theorem unitDescendedParameterMap_toLaurent (p : A[X]) :
    unitDescendedParameterMap φ (Polynomial.toLaurent p) =
      Polynomial.toLaurent (p.map φ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [map_add, Polynomial.map_add] using congrArg₂ (· + ·) hp hq
  | monomial d c =>
    simp [unitDescendedParameterMap, multiplicativeCoordinate]

theorem unitDescendedParameterMap_phase (n : ℕ) (u : Aˣ) :
    unitDescendedParameterMap φ (Polynomial.toLaurent (unitDescendedCubicPhase n u)) =
      Polynomial.toLaurent
        (unitDescendedCubicPhase n (Units.map φ.toMonoidHom u)) := by
  rw [unitDescendedParameterMap_toLaurent]
  apply congrArg Polynomial.toLaurent
  simp only [unitDescendedCubicPhase, phasePoly, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_comp,
    Polynomial.map_mul, Polynomial.map_C]
  rfl

variable (ℓ : ℕ) [Fact ℓ.Prime]

def unitDescendedQuadratic_parameterPullbackIso (n : ℕ) (u : Aˣ) :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (unitDescendedParameterMorphism φ) (unitDescendedQuadraticSheaf ℓ n u) ≅
        liftCoefficientModule
          (unitDescendedQuadraticSheaf ℓ n (Units.map φ.toMonoidHom u)) := by
  letI : Algebra (LaurentPolynomial A) (LaurentPolynomial B) :=
    (unitDescendedParameterMap φ).toAlgebra
  have e₀ := quadraticKummerLadicSheaf_pullbackIso
    (A := LaurentPolynomial A) (B := LaurentPolynomial B) ℓ
    (multiplicativeCoordinate A ^ e n * (unitLaurentConstant u)⁻¹)
  change pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (unitDescendedParameterMorphism φ) (unitDescendedQuadraticSheaf ℓ n u) ≅
    liftCoefficientModule (quadraticKummerLadicSheaf ℓ
      (Units.map (unitDescendedParameterMap φ).toMonoidHom
        (multiplicativeCoordinate A ^ e n * (unitLaurentConstant u)⁻¹))) at e₀
  rw [map_mul, map_pow, map_inv, unitDescendedParameterMap_coordinate,
    unitDescendedParameterMap_constant] at e₀
  exact e₀

def unitDescendedCubic_parameterPullbackIso (n : ℕ) (u : Aˣ) :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (unitDescendedParameterMorphism φ) (unitDescendedCubicSheaf ℓ n u) ≅
        liftCoefficientModule
          (unitDescendedCubicSheaf ℓ n (Units.map φ.toMonoidHom u)) := by
  letI : Algebra (LaurentPolynomial A) (LaurentPolynomial B) :=
    (unitDescendedParameterMap φ).toAlgebra
  have e₀ := primeASLadicSheaf_pullbackIso 3
    (A := LaurentPolynomial A) (B := LaurentPolynomial B) ℓ
    (Polynomial.toLaurent (unitDescendedCubicPhase n u))
  change pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (unitDescendedParameterMorphism φ) (unitDescendedCubicSheaf ℓ n u) ≅
    liftCoefficientModule (primeASLadicSheaf 3 ℓ
      (unitDescendedParameterMap φ (Polynomial.toLaurent (unitDescendedCubicPhase n u)))) at e₀
  rw [unitDescendedParameterMap_phase] at e₀
  exact e₀

def unitDescendedTensor_parameterPullbackIso (n : ℕ) (u : Aˣ) :
    (largeCoefficientPullback (primeCoefficientField 3 ℓ)
      (unitDescendedParameterMorphism φ)).obj (unitDescendedTensorSheaf ℓ n u) ≅
        unitDescendedTensorSheaf ℓ n (Units.map φ.toMonoidHom u) :=
  coefficientTensorPullbackIso (primeCoefficientField 3 ℓ)
    (unitDescendedParameterMorphism φ)
    (unitDescendedQuadraticSheaf ℓ n u) (unitDescendedCubicSheaf ℓ n u)
    (quadraticKummerLadicSheaf_isLisse ℓ _) (primeASLadicSheaf_isLisse 3 ℓ _) ≪≫
  moduleTensorIso
    (R := coefficientCommRingPresheaf (Spec (.of (LaurentPolynomial B)))
      (ULift.{1} (primeCoefficientField 3 ℓ)))
    (unitDescendedQuadratic_parameterPullbackIso φ ℓ n u)
    (unitDescendedCubic_parameterPullbackIso φ ℓ n u)

end Ree
