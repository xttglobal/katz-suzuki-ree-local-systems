/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeFullTensorDescent

/-! The integrand substitution over a coefficient ring with an invertible
parameter. This applies to the whole Laurent parameter ring, rather than only
its field-valued fibers. Coefficient cohomology is separate. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial CategoryTheory AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {A : Type} [CommRing A] [Nontrivial A] [CharP A 3]

noncomputable def unitDescendedCubicPhase (n : ℕ) (u : Aˣ) : A[X] :=
  (phasePoly n).comp (C ((u⁻¹ : Aˣ) : A) * X ^ e n) + X

theorem unitDescendedCubicPhase_fourier (n : ℕ) (t : Aˣ) :
    (unitDescendedCubicPhase n (t ^ e n)).comp (C (t : A) * X) =
      katzPoly n + C (t : A) * X := by
  have hc : (((t ^ e n)⁻¹ : Aˣ) : A) * (t : A) ^ e n = (1 : A) := by
    change (((t ^ e n)⁻¹ : Aˣ) : A) * ((t ^ e n : Aˣ) : A) = (1 : A)
    exact Units.inv_mul (t ^ e n)
  have hinner : (C (((t ^ e n)⁻¹ : Aˣ) : A) * X ^ e n : A[X]).comp
      (C (t : A) * X) = X ^ e n := by
    simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow]
    rw [← mul_assoc, ← C_mul, hc, C_1, one_mul]
  rw [unitDescendedCubicPhase, add_comp, comp_assoc, hinner, X_comp]
  rfl

def unitLaurentConstant (r : Aˣ) : (LaurentPolynomial A)ˣ :=
  Units.map LaurentPolynomial.C.toMonoidHom r

def unitLaurentScale (r : Aˣ) : LaurentPolynomial A →+* LaurentPolynomial A :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C
    (unitLaurentConstant r * multiplicativeCoordinate A)

def unitLaurentScaleMorphism (r : Aˣ) :
    Spec (.of (LaurentPolynomial A)) ⟶ Spec (.of (LaurentPolynomial A)) :=
  Spec.map (CommRingCat.ofHom (unitLaurentScale r))

theorem unitLaurentScale_coordinate (r : Aˣ) :
    Units.map (unitLaurentScale r).toMonoidHom (multiplicativeCoordinate A) =
      unitLaurentConstant r * multiplicativeCoordinate A := by
  apply Units.ext
  change LaurentPolynomial.eval₂ LaurentPolynomial.C
    (unitLaurentConstant r * multiplicativeCoordinate A) (LaurentPolynomial.T (1 : ℤ)) = _
  simpa only [Nat.cast_one, pow_one] using LaurentPolynomial.eval₂_T_n LaurentPolynomial.C
    (unitLaurentConstant r * multiplicativeCoordinate A) 1

theorem unitLaurentScale_constant (r u : Aˣ) :
    Units.map (unitLaurentScale r).toMonoidHom (unitLaurentConstant u) =
      unitLaurentConstant u := by
  apply Units.ext
  exact LaurentPolynomial.eval₂_C _ _ (u : A)

theorem unitLaurentScale_toLaurent (r : Aˣ) (f : A[X]) :
    unitLaurentScale r (Polynomial.toLaurent f) =
      Polynomial.toLaurent (f.comp (C (r : A) * X)) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simpa only [map_add, add_comp] using congrArg₂ (· + ·) hf hg
  | monomial d c =>
    simp only [unitLaurentScale, LaurentPolynomial.eval₂_toLaurent,
      Polynomial.eval₂_monomial, Polynomial.monomial_comp,
      map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X] <;> rfl

/-- Scaling is an automorphism over the entire coefficient ring. -/
theorem unitLaurentScale_inv_comp (r : Aˣ) :
    (unitLaurentScale r).comp (unitLaurentScale r⁻¹) = RingHom.id (LaurentPolynomial A) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : A[X]))
  apply RingHom.ext
  intro f
  change unitLaurentScale r (unitLaurentScale r⁻¹ (Polynomial.toLaurent f)) =
    Polynomial.toLaurent f
  rw [unitLaurentScale_toLaurent, unitLaurentScale_toLaurent]
  apply congrArg Polynomial.toLaurent
  have hc : ((r⁻¹ : Aˣ) : A) * (r : A) = 1 := Units.inv_mul r
  have hpoly : (C ((r⁻¹ : Aˣ) : A) * X : A[X]).comp (C (r : A) * X) = X := by
    rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, hc, C_1, one_mul]
  rw [comp_assoc, hpoly, comp_X]

def unitLaurentScaleEquiv (r : Aˣ) : LaurentPolynomial A ≃+* LaurentPolynomial A :=
  RingEquiv.ofRingHom (unitLaurentScale r) (unitLaurentScale r⁻¹)
    (unitLaurentScale_inv_comp r)
    (by simpa only [inv_inv] using unitLaurentScale_inv_comp r⁻¹)

def unitLaurentScaleSchemeIso (r : Aˣ) :
    Spec (.of (LaurentPolynomial A)) ≅ Spec (.of (LaurentPolynomial A)) :=
  Scheme.Spec.mapIso (unitLaurentScaleEquiv r).toCommRingCatIso.op

theorem unitLaurentScaleMorphism_over (r : Aˣ) :
    unitLaurentScaleMorphism r ≫ Spec.map (CommRingCat.ofHom (LaurentPolynomial.C :
      A →+* LaurentPolynomial A)) =
        Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : A →+* LaurentPolynomial A)) := by
  rw [unitLaurentScaleMorphism, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change unitLaurentScale r (LaurentPolynomial.C c) = LaurentPolynomial.C c
  exact LaurentPolynomial.eval₂_C _ _ c

variable (ℓ : ℕ) [Fact ℓ.Prime]

def unitDescendedQuadraticSheaf (n : ℕ) (u : Aˣ) :=
  quadraticKummerLadicSheaf ℓ
    (multiplicativeCoordinate A ^ e n * (unitLaurentConstant u)⁻¹)

def unitDescendedCubicSheaf (n : ℕ) (u : Aˣ) :=
  primeASLadicSheaf 3 ℓ (Polynomial.toLaurent (unitDescendedCubicPhase n u))

def unitDescendedTensorSheaf (n : ℕ) (u : Aˣ) :=
  coefficientTensor (unitDescendedQuadraticSheaf ℓ n u)
    (unitDescendedCubicSheaf ℓ n u)

def unitDescendedQuadratic_pullbackIso (n : ℕ) (t : Aˣ) :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (unitLaurentScaleMorphism t) (unitDescendedQuadraticSheaf ℓ n (t ^ e n)) ≅
        liftCoefficientModule (quadraticInputSheaf A ℓ) := by
  letI : Algebra (LaurentPolynomial A) (LaurentPolynomial A) :=
    (unitLaurentScale t).toAlgebra
  have e₀ := quadraticKummerLadicSheaf_pullbackIso
    (A := LaurentPolynomial A) (B := LaurentPolynomial A) ℓ
    (multiplicativeCoordinate A ^ e n * (unitLaurentConstant (t ^ e n))⁻¹)
  change pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (unitLaurentScaleMorphism t) (unitDescendedQuadraticSheaf ℓ n (t ^ e n)) ≅
    liftCoefficientModule (quadraticKummerLadicSheaf ℓ
      (Units.map (unitLaurentScale t).toMonoidHom
        (multiplicativeCoordinate A ^ e n * (unitLaurentConstant (t ^ e n))⁻¹))) at e₀
  have hpow : unitLaurentConstant (t ^ e n) = unitLaurentConstant t ^ e n :=
    (Units.map LaurentPolynomial.C.toMonoidHom).map_pow t (e n)
  rw [map_mul, map_pow, map_inv, unitLaurentScale_coordinate,
    unitLaurentScale_constant, hpow] at e₀
  exact e₀ ≪≫
    (coefficientModuleLiftFunctor (Spec (.of (LaurentPolynomial A)))
      (primeCoefficientField 3 ℓ)).mapIso
        (quadraticSheaf_descentIso ℓ n (unitLaurentConstant t) (multiplicativeCoordinate A))

def unitDescendedCubic_pullbackIso (n : ℕ) (t : Aˣ) :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (unitLaurentScaleMorphism t) (unitDescendedCubicSheaf ℓ n (t ^ e n)) ≅
        liftCoefficientModule (fourierCubicLaurentFiberSheaf ℓ n (t : A)) := by
  letI : Algebra (LaurentPolynomial A) (LaurentPolynomial A) :=
    (unitLaurentScale t).toAlgebra
  have e₀ := primeASLadicSheaf_pullbackIso 3
    (A := LaurentPolynomial A) (B := LaurentPolynomial A) ℓ
    (Polynomial.toLaurent (unitDescendedCubicPhase n (t ^ e n)))
  change pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (unitLaurentScaleMorphism t) (unitDescendedCubicSheaf ℓ n (t ^ e n)) ≅
    liftCoefficientModule (primeASLadicSheaf 3 ℓ
      (unitLaurentScale t (Polynomial.toLaurent (unitDescendedCubicPhase n (t ^ e n))))) at e₀
  rw [unitLaurentScale_toLaurent, unitDescendedCubicPhase_fourier] at e₀
  exact e₀

/-- The whole integrand comparison, including the quadratic line. -/
def unitDescendedTensor_pullbackIso (n : ℕ) (t : Aˣ) :
    (largeCoefficientPullback (primeCoefficientField 3 ℓ)
      (unitLaurentScaleMorphism t)).obj (unitDescendedTensorSheaf ℓ n (t ^ e n)) ≅
        fourierTensorFiberSheaf ℓ n (t : A) :=
  coefficientTensorPullbackIso (primeCoefficientField 3 ℓ)
    (unitLaurentScaleMorphism t)
    (unitDescendedQuadraticSheaf ℓ n (t ^ e n))
    (unitDescendedCubicSheaf ℓ n (t ^ e n))
    (quadraticKummerLadicSheaf_isLisse ℓ _) (primeASLadicSheaf_isLisse 3 ℓ _) ≪≫
  moduleTensorIso
    (R := coefficientCommRingPresheaf (Spec (.of (LaurentPolynomial A)))
      (ULift.{1} (primeCoefficientField 3 ℓ)))
    (unitDescendedQuadratic_pullbackIso ℓ n t)
    (unitDescendedCubic_pullbackIso ℓ n t)

end Ree
