/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeFourierDescent
public import Ree.ReeKummerDescent
public import Ree.FourierTensorFamily
public import Ladic.CoefficientTensorPullbackIso

@[expose] public section

/-! # inverse-image comparisons for the full Ree tensor integrand

Both character factors are retained under the coordinate substitutions of
the paper, §1. The first comparison lands in the `fourierTensorFiberSheaf`;
the second lands in the explicit local tensor `L_chi2(s*w) ⊗
L_psi(descentPhase n s)`. Tensor inverse-image compatibility is the theorem
for the constructed rank-one lines. The phase and its quadratic twist are
Katz's (Katz 2019, §3).
-/

namespace Ree
open Polynomial CategoryTheory AlgebraicGeometry Ladic

variable {K : Type} [Field K] [CharP K 3]

noncomputable def laurentConstantUnit (r : Kˣ) : (LaurentPolynomial K)ˣ :=
  Units.map LaurentPolynomial.C.toMonoidHom r

noncomputable def laurentCoordinateScale (r : Kˣ) :
    LaurentPolynomial K →+* LaurentPolynomial K :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C
    (laurentConstantUnit r * multiplicativeCoordinate K)

noncomputable def laurentCoordinateScaleMorphism (r : Kˣ) :
    Spec (.of (LaurentPolynomial K)) ⟶ Spec (.of (LaurentPolynomial K)) :=
  Spec.map (CommRingCat.ofHom (laurentCoordinateScale r))

theorem laurentCoordinateScale_coordinate (r : Kˣ) :
    Units.map (laurentCoordinateScale r).toMonoidHom (multiplicativeCoordinate K) =
      laurentConstantUnit r * multiplicativeCoordinate K := by
  apply Units.ext
  change laurentCoordinateScale r (LaurentPolynomial.T 1) = _
  simp [laurentCoordinateScale]

theorem laurentCoordinateScale_constant (r u : Kˣ) :
    Units.map (laurentCoordinateScale r).toMonoidHom (laurentConstantUnit u) =
      laurentConstantUnit u := by
  apply Units.ext
  change laurentCoordinateScale r (LaurentPolynomial.C (u : K)) = LaurentPolynomial.C (u : K)
  exact LaurentPolynomial.eval₂_C _ _ _

theorem laurentConstantUnit_pow (r : Kˣ) (d : ℕ) :
    laurentConstantUnit (r^d) = laurentConstantUnit r ^ d :=
  (Units.map LaurentPolynomial.C.toMonoidHom).map_pow r d

theorem laurentCoordinateScale_toLaurent (r : Kˣ) (f : K[X]) :
    laurentCoordinateScale r (Polynomial.toLaurent f) =
      Polynomial.toLaurent (f.comp (C (r : K) * X)) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simpa only [map_add, add_comp] using congrArg₂ (· + ·) hf hg
  | monomial d c =>
    simp only [laurentCoordinateScale, LaurentPolynomial.eval₂_toLaurent,
      Polynomial.eval₂_monomial, Polynomial.monomial_comp,
      map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X] <;> rfl

/-- The forward substitution z=t*x, matching the direction of pullback
from the descended integrand to the original Fourier fiber. -/
theorem descendedCubicPhase_fourier (n : ℕ) (t : K) (ht : t ≠ 0) :
    (descendedCubicPhase n (t^e n)).comp (C t * X) = katzPoly n + C t * X := by
  have hinner : (C ((t^e n)⁻¹) * X^e n : K[X]).comp (C t * X) = X^e n := by
    simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (pow_ne_zero _ ht), C_1, one_mul]
  change (descendedCubicPhase n (t^e n)).comp (C t * X) =
    (phasePoly n).comp (X^e n) + C t * X
  rw [descendedCubicPhase, add_comp, comp_assoc, hinner, X_comp]

noncomputable def descendedLaurentQuadraticParameter (n : ℕ) (u : Kˣ) :
    (LaurentPolynomial K)ˣ :=
  multiplicativeCoordinate K ^ e n * (laurentConstantUnit u)⁻¹

theorem laurentCoordinateScale_descendedParameter (n : ℕ) (r u : Kˣ) :
    Units.map (laurentCoordinateScale r).toMonoidHom
        (descendedLaurentQuadraticParameter n u) =
      (laurentConstantUnit r * multiplicativeCoordinate K)^e n *
        (laurentConstantUnit u)⁻¹ := by
  simp only [descendedLaurentQuadraticParameter, map_mul, map_pow, map_inv,
    laurentCoordinateScale_coordinate, laurentCoordinateScale_constant]

variable (ℓ : ℕ) [Fact ℓ.Prime]

noncomputable def descendedLaurentQuadraticSheaf (n : ℕ) (u : Kˣ) :=
  quadraticKummerLadicSheaf ℓ (descendedLaurentQuadraticParameter n u)

noncomputable def descendedLaurentCubicSheaf (n : ℕ) (u : Kˣ) :=
  primeASLadicSheaf 3 ℓ (Polynomial.toLaurent (descendedCubicPhase n (u : K)))

noncomputable def descendedTensorSheaf (n : ℕ) (u : Kˣ) :=
  coefficientTensor (descendedLaurentQuadraticSheaf ℓ n u)
    (descendedLaurentCubicSheaf ℓ n u)

noncomputable def localLaurentQuadraticSheaf (s : Kˣ) :=
  quadraticKummerLadicSheaf ℓ (laurentConstantUnit s * multiplicativeCoordinate K)

noncomputable def localLaurentCubicSheaf (n : ℕ) (s : Kˣ) :=
  primeASLadicSheaf 3 ℓ (Polynomial.toLaurent (descentPhase n (s : K)))

noncomputable def localTensorSheaf (n : ℕ) (s : Kˣ) :=
  coefficientTensor (localLaurentQuadraticSheaf ℓ s) (localLaurentCubicSheaf ℓ n s)

noncomputable def descendedQuadratic_fourierPullbackIso (n : ℕ) (t : Kˣ) :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (laurentCoordinateScaleMorphism t) (descendedLaurentQuadraticSheaf ℓ n (t^e n)) ≅
        liftCoefficientModule (quadraticInputSheaf K ℓ) := by
  letI : Algebra (LaurentPolynomial K) (LaurentPolynomial K) :=
    (laurentCoordinateScale t).toAlgebra
  have e₀ := quadraticKummerLadicSheaf_pullbackIso
    (A := LaurentPolynomial K) (B := LaurentPolynomial K) ℓ
    (descendedLaurentQuadraticParameter n (t^e n))
  change pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (laurentCoordinateScaleMorphism t) (descendedLaurentQuadraticSheaf ℓ n (t^e n)) ≅
    liftCoefficientModule (quadraticKummerLadicSheaf ℓ
      (Units.map (laurentCoordinateScale t).toMonoidHom
        (descendedLaurentQuadraticParameter n (t^e n)))) at e₀
  rw [laurentCoordinateScale_descendedParameter, laurentConstantUnit_pow] at e₀
  exact e₀ ≪≫
    (coefficientModuleLiftFunctor (Spec (.of (LaurentPolynomial K)))
      (primeCoefficientField 3 ℓ)).mapIso
        (quadraticSheaf_descentIso ℓ n (laurentConstantUnit t) (multiplicativeCoordinate K))

noncomputable def descendedCubic_fourierPullbackIso (n : ℕ) (t : Kˣ) :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (laurentCoordinateScaleMorphism t) (descendedLaurentCubicSheaf ℓ n (t^e n)) ≅
        liftCoefficientModule (fourierCubicLaurentFiberSheaf ℓ n (t : K)) := by
  letI : Algebra (LaurentPolynomial K) (LaurentPolynomial K) :=
    (laurentCoordinateScale t).toAlgebra
  have e₀ := primeASLadicSheaf_pullbackIso 3
    (A := LaurentPolynomial K) (B := LaurentPolynomial K) ℓ
    (Polynomial.toLaurent (descendedCubicPhase n ((t^e n : Kˣ) : K)))
  change pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (laurentCoordinateScaleMorphism t) (descendedLaurentCubicSheaf ℓ n (t^e n)) ≅
    liftCoefficientModule (primeASLadicSheaf 3 ℓ
      (laurentCoordinateScale t
        (Polynomial.toLaurent (descendedCubicPhase n ((t : K)^e n))))) at e₀
  rw [laurentCoordinateScale_toLaurent, descendedCubicPhase_fourier n (t : K) t.ne_zero] at e₀
  exact e₀

/-- Both character factors, with inverse image and tensor compatibility,
identify with the Fourier tensor fiber. -/
noncomputable def descendedTensor_fourierPullbackIso (n : ℕ) (t : Kˣ) :
    (largeCoefficientPullback (primeCoefficientField 3 ℓ)
      (laurentCoordinateScaleMorphism t)).obj (descendedTensorSheaf ℓ n (t^e n)) ≅
        fourierTensorFiberSheaf ℓ n (t : K) :=
  coefficientTensorPullbackIso (primeCoefficientField 3 ℓ)
    (laurentCoordinateScaleMorphism t)
    (descendedLaurentQuadraticSheaf ℓ n (t^e n))
    (descendedLaurentCubicSheaf ℓ n (t^e n))
    (quadraticKummerLadicSheaf_isLisse ℓ _) (primeASLadicSheaf_isLisse 3 ℓ _) ≪≫
  moduleTensorIso
    (R := coefficientCommRingPresheaf (Spec (.of (LaurentPolynomial K)))
      (ULift.{1} (primeCoefficientField 3 ℓ)))
    (descendedQuadratic_fourierPullbackIso ℓ n t)
    (descendedCubic_fourierPullbackIso ℓ n t)

noncomputable def descendedQuadratic_localPullbackIso (n : ℕ) (s : Kˣ) :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (laurentCoordinateScaleMorphism (s^a n))
      (descendedLaurentQuadraticSheaf ℓ n (s^(q n * (q n - 1)))) ≅
        liftCoefficientModule (localLaurentQuadraticSheaf ℓ s) := by
  letI : Algebra (LaurentPolynomial K) (LaurentPolynomial K) :=
    (laurentCoordinateScale (s^a n)).toAlgebra
  have e₀ := quadraticKummerLadicSheaf_pullbackIso
    (A := LaurentPolynomial K) (B := LaurentPolynomial K) ℓ
    (descendedLaurentQuadraticParameter n (s^(q n * (q n - 1))))
  change pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (laurentCoordinateScaleMorphism (s^a n))
      (descendedLaurentQuadraticSheaf ℓ n (s^(q n * (q n - 1)))) ≅
    liftCoefficientModule (quadraticKummerLadicSheaf ℓ
      (Units.map (laurentCoordinateScale (s^a n)).toMonoidHom
        (descendedLaurentQuadraticParameter n (s^(q n * (q n - 1)))))) at e₀
  rw [laurentCoordinateScale_descendedParameter, laurentConstantUnit_pow,
    laurentConstantUnit_pow] at e₀
  exact e₀ ≪≫
    (coefficientModuleLiftFunctor (Spec (.of (LaurentPolynomial K)))
      (primeCoefficientField 3 ℓ)).mapIso
        (quadraticSheaf_localIso ℓ n (laurentConstantUnit s) (multiplicativeCoordinate K))

noncomputable def descendedCubic_localPullbackIso (n : ℕ) (s : Kˣ) :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (laurentCoordinateScaleMorphism (s^a n))
      (descendedLaurentCubicSheaf ℓ n (s^(q n * (q n - 1)))) ≅
        liftCoefficientModule (localLaurentCubicSheaf ℓ n s) := by
  letI : Algebra (LaurentPolynomial K) (LaurentPolynomial K) :=
    (laurentCoordinateScale (s^a n)).toAlgebra
  have e₀ := primeASLadicSheaf_pullbackIso 3
    (A := LaurentPolynomial K) (B := LaurentPolynomial K) ℓ
    (Polynomial.toLaurent (descendedCubicPhase n ((s : K)^(q n * (q n - 1)))))
  change pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (laurentCoordinateScaleMorphism (s^a n))
      (descendedLaurentCubicSheaf ℓ n (s^(q n * (q n - 1)))) ≅
    liftCoefficientModule (primeASLadicSheaf 3 ℓ
      (laurentCoordinateScale (s^a n)
        (Polynomial.toLaurent (descendedCubicPhase n ((s : K)^(q n * (q n - 1))))))) at e₀
  rw [laurentCoordinateScale_toLaurent] at e₀
  change pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (laurentCoordinateScaleMorphism (s^a n))
      (descendedLaurentCubicSheaf ℓ n (s^(q n * (q n - 1)))) ≅
    liftCoefficientModule (primeASLadicSheaf 3 ℓ
      (Polynomial.toLaurent ((descendedCubicPhase n ((s : K)^(q n * (q n - 1)))).comp
        (C ((s : K)^a n) * X)))) at e₀
  rw [descendedCubicPhase_local n (s : K) s.ne_zero] at e₀
  exact e₀

/-- The full local integrand includes exactly the retained quadratic factor
L_chi2(s*w) and the cubic local-center phase. -/
noncomputable def descendedTensor_localPullbackIso (n : ℕ) (s : Kˣ) :
    (largeCoefficientPullback (primeCoefficientField 3 ℓ)
      (laurentCoordinateScaleMorphism (s^a n))).obj
      (descendedTensorSheaf ℓ n (s^(q n * (q n - 1)))) ≅ localTensorSheaf ℓ n s :=
  coefficientTensorPullbackIso (primeCoefficientField 3 ℓ)
    (laurentCoordinateScaleMorphism (s^a n))
    (descendedLaurentQuadraticSheaf ℓ n (s^(q n * (q n - 1))))
    (descendedLaurentCubicSheaf ℓ n (s^(q n * (q n - 1))))
    (quadraticKummerLadicSheaf_isLisse ℓ _) (primeASLadicSheaf_isLisse 3 ℓ _) ≪≫
  moduleTensorIso
    (R := coefficientCommRingPresheaf (Spec (.of (LaurentPolynomial K)))
      (ULift.{1} (primeCoefficientField 3 ℓ)))
    (descendedQuadratic_localPullbackIso ℓ n s)
    (descendedCubic_localPullbackIso ℓ n s)

end Ree
