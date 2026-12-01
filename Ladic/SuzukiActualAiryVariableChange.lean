/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SuzukiActualAiryFamily

/-! The affine-line change of variable in the Airy descent formula. The
comparison is between character sheaves over a specified nonzero parameter. -/
noncomputable section
namespace Suzuki
open Polynomial CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
variable {K : Type} [Field K] [CharP K 2]

def actualDescendedParameterPhase (n : ℕ) (t : Kˣ) : W₂ (K[X]) :=
  Q n (C (↑t⁻¹ : K) * X ^ e n) + W₂.pair 0 X

/-- An automorphism of the affine coordinate ring, with explicit inverse. -/
def actualAiryScaleEquiv (a : Kˣ) : K[X] ≃ₐ[K] K[X] :=
  algEquivOfCompEqX (C (a : K) * X) (C (↑a⁻¹ : K) * X)
    (by simp [← C_mul, ← mul_assoc])
    (by simp [← C_mul, ← mul_assoc])

def actualAiryScaleSchemeIso (a : Kˣ) : Spec (.of (K[X])) ≅ Spec (.of (K[X])) :=
  Scheme.Spec.mapIso (actualAiryScaleEquiv a).toRingEquiv.toCommRingCatIso.op

omit [CharP K 2] in
theorem actualAiryScale_phase (n : ℕ) (a : Kˣ) :
    W₂.map (actualAiryScaleEquiv a).toRingHom (actualDescendedParameterPhase n (a ^ e n)) =
      actualAiryParameterPhase n (a : K) := by
  simp [actualDescendedParameterPhase, actualAiryParameterPhase, actualAiryScaleEquiv,
    map_Q, mul_pow, ← mul_assoc]
  congr 1
  rw [← map_pow, ← map_mul]
  simp [pow_ne_zero _ a.ne_zero]

/-- Inverse image under the affine-line automorphism gives the original Airy
character sheaf at a, from the descended phase at t=a^e. -/
def actualAiryScale_characterIso (n ℓ : ℕ) [Fact ℓ.Prime] (a : Kˣ) :
    pullbackLiftedCoefficientModule (fourthCoefficientField ℓ)
      (Spec.map (CommRingCat.ofHom (actualAiryScaleEquiv a).toRingHom))
      (wittLadicSheaf ℓ (actualDescendedParameterPhase n (a ^ e n))) ≅
    liftCoefficientModule (wittLadicSheaf ℓ (actualAiryParameterPhase n (a : K))) := by
  letI : Algebra K[X] K[X] := (actualAiryScaleEquiv a).toRingHom.toAlgebra
  exact (wittLadicSheaf_pullbackIso (B := K[X]) ℓ
    (actualDescendedParameterPhase n (a ^ e n))) ≪≫
    (coefficientModuleLiftFunctor _ (fourthCoefficientField ℓ)).mapIso
      (eqToIso (congrArg (wittLadicSheaf ℓ) (actualAiryScale_phase n a)))

end Suzuki
