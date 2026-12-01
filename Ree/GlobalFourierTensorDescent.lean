/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.UnitFourierDescent

/-! Global inverse-image comparison over the Laurent parameter ring. The
parameter is the coordinate of Gm itself, not a selected field-valued
point. Both character factors and their tensor are retained. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial CategoryTheory AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (K : Type) [CommRing K] [Nontrivial K] [CharP K 3]

/-- Open the parameter coordinate t; keep the invertible integration x. -/
def globalFourierParameterMap :
    LaurentPolynomial K[X] →+* LaurentPolynomial (LaurentPolynomial K) :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp Polynomial.toLaurent)
    (multiplicativeCoordinate (LaurentPolynomial K))

def globalFourierParameterMorphism :
    Spec (.of (LaurentPolynomial (LaurentPolynomial K))) ⟶
      Spec (.of (LaurentPolynomial K[X])) :=
  Spec.map (CommRingCat.ofHom (globalFourierParameterMap K))

theorem globalFourierParameter_coordinate :
    Units.map (globalFourierParameterMap K).toMonoidHom (multiplicativeCoordinate K[X]) =
      multiplicativeCoordinate (LaurentPolynomial K) := by
  apply Units.ext
  change LaurentPolynomial.eval₂
    (LaurentPolynomial.C.comp (Polynomial.toLaurent : K[X] →+* LaurentPolynomial K))
    (multiplicativeCoordinate (LaurentPolynomial K)) (LaurentPolynomial.T (1 : ℤ)) = _
  simpa only [Nat.cast_one, pow_one] using LaurentPolynomial.eval₂_T_n
    (LaurentPolynomial.C.comp (Polynomial.toLaurent : K[X] →+* LaurentPolynomial K))
    (multiplicativeCoordinate (LaurentPolynomial K)) 1

theorem globalFourierParameter_toLaurent (p : K[X][X]) :
    globalFourierParameterMap K (Polynomial.toLaurent p) =
      Polynomial.toLaurent (p.map (Polynomial.toLaurent : K[X] →+* LaurentPolynomial K)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [map_add, Polynomial.map_add] using congrArg₂ (· + ·) hp hq
  | monomial d c =>
    simp [globalFourierParameterMap, multiplicativeCoordinate]

theorem globalFourierParameter_phase (n : ℕ) :
    globalFourierParameterMap K (Polynomial.toLaurent (fourierPhase (K := K) n)) =
      Polynomial.toLaurent (katzPoly (k := LaurentPolynomial K) n +
        C (LaurentPolynomial.T 1) * X) := by
  rw [globalFourierParameter_toLaurent]
  apply congrArg Polynomial.toLaurent
  simp [fourierPhase, katzPoly, phasePoly]

variable (ℓ : ℕ) [Fact ℓ.Prime]

def globalFourierQuadratic_parameterIso :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (globalFourierParameterMorphism K) (quadraticInputSheaf K[X] ℓ) ≅
        liftCoefficientModule (quadraticInputSheaf (LaurentPolynomial K) ℓ) := by
  letI : Algebra (LaurentPolynomial K[X]) (LaurentPolynomial (LaurentPolynomial K)) :=
    (globalFourierParameterMap K).toAlgebra
  have e₀ := quadraticKummerLadicSheaf_pullbackIso
    (A := LaurentPolynomial K[X]) (B := LaurentPolynomial (LaurentPolynomial K)) ℓ
    (multiplicativeCoordinate K[X])
  change pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (globalFourierParameterMorphism K) (quadraticInputSheaf K[X] ℓ) ≅
    liftCoefficientModule (quadraticKummerLadicSheaf ℓ
      (Units.map (globalFourierParameterMap K).toMonoidHom (multiplicativeCoordinate K[X]))) at e₀
  rw [globalFourierParameter_coordinate] at e₀
  exact e₀

def globalFourierCubic_parameterIso (n : ℕ) :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (globalFourierParameterMorphism K) (fourierCubicLaurentSheaf (K := K) ℓ n) ≅
        liftCoefficientModule (fourierCubicLaurentFiberSheaf ℓ n
          (LaurentPolynomial.T 1 : LaurentPolynomial K)) := by
  letI : Algebra (LaurentPolynomial K[X]) (LaurentPolynomial (LaurentPolynomial K)) :=
    (globalFourierParameterMap K).toAlgebra
  have e₀ := primeASLadicSheaf_pullbackIso 3
    (A := LaurentPolynomial K[X]) (B := LaurentPolynomial (LaurentPolynomial K)) ℓ
    (Polynomial.toLaurent (fourierPhase (K := K) n))
  change pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (globalFourierParameterMorphism K) (fourierCubicLaurentSheaf (K := K) ℓ n) ≅
    liftCoefficientModule (primeASLadicSheaf 3 ℓ
      (globalFourierParameterMap K (Polynomial.toLaurent (fourierPhase (K := K) n)))) at e₀
  rw [globalFourierParameter_phase] at e₀
  exact e₀

def globalFourierTensor_parameterIso (n : ℕ) :
    (largeCoefficientPullback (primeCoefficientField 3 ℓ)
      (globalFourierParameterMorphism K)).obj (fourierTensorFamilySheaf (K := K) ℓ n) ≅
        fourierTensorFiberSheaf ℓ n (LaurentPolynomial.T 1 : LaurentPolynomial K) :=
  coefficientTensorPullbackIso (primeCoefficientField 3 ℓ)
    (globalFourierParameterMorphism K)
    (quadraticInputSheaf K[X] ℓ) (fourierCubicLaurentSheaf (K := K) ℓ n)
    (quadraticInputSheaf_isLisse K[X] ℓ) (primeASLadicSheaf_isLisse 3 ℓ _) ≪≫
  moduleTensorIso
    (R := coefficientCommRingPresheaf (Spec (.of (LaurentPolynomial (LaurentPolynomial K))))
      (ULift.{1} (primeCoefficientField 3 ℓ)))
    (globalFourierQuadratic_parameterIso K ℓ) (globalFourierCubic_parameterIso K ℓ n)

/-- The original global integrand restricted to t != 0 agrees with the
coordinate-scaled descended integrand over the Laurent t-ring. -/
def globalFourierTensor_descentIso (n : ℕ) :
    (largeCoefficientPullback (primeCoefficientField 3 ℓ)
      (globalFourierParameterMorphism K)).obj (fourierTensorFamilySheaf (K := K) ℓ n) ≅
    (largeCoefficientPullback (primeCoefficientField 3 ℓ)
      (unitLaurentScaleMorphism (multiplicativeCoordinate K))).obj
        (unitDescendedTensorSheaf ℓ n (multiplicativeCoordinate K ^ e n)) :=
  globalFourierTensor_parameterIso K ℓ n ≪≫
    (unitDescendedTensor_pullbackIso ℓ n (multiplicativeCoordinate K)).symm

end Ree
