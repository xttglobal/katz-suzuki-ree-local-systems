/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittFourBasis
import Suzuki.WittDeck
import Mathlib.Algebra.Algebra.Pi

/-! The zero-phase Witt algebra is the product of four copies of the
base ring. The isomorphism evaluates at the four constant Witt solutions;
an explicit interpolation formula proves both inverse identities.
-/

namespace Suzuki

theorem wittF2_cases (b : W₂ (ZMod 2)) :
    b = W₂.pair 0 0 ∨ b = W₂.pair 0 1 ∨ b = W₂.pair 1 0 ∨ b = W₂.pair 1 1 := by
  have hh (x : ZMod 2) : x = 0 ∨ x = 1 := by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hh (b.coeff 0) with h₀ | h₀ <;> rcases hh (b.coeff 1) with h₁ | h₁ <;>
    rw [W₂.eq_pair b, h₀, h₁] <;> simp

variable {A : Type*} [CommRing A] [Nontrivial A] [CharP A 2]

noncomputable def wittZeroEvaluation (b : W₂ (ZMod 2)) : WittAlgebra (0 : W₂ A) →ₐ[A] A :=
  wittLift 0 (wittConstant b) (by rw [wittConstant_AS, map_zero])

omit [Nontrivial A] in
theorem wittZeroEvaluation_zero (b : W₂ (ZMod 2)) :
    wittZeroEvaluation (A := A) b (wittGeneratorZero 0) =
      ZMod.castHom (dvd_refl 2) A (b.coeff 0) := wittLift_zero _ _ _

omit [Nontrivial A] in
theorem wittZeroEvaluation_one (b : W₂ (ZMod 2)) :
    wittZeroEvaluation (A := A) b (wittGeneratorOne 0) =
      ZMod.castHom (dvd_refl 2) A (b.coeff 1) := wittLift_one _ _ _

omit [Nontrivial A] in
theorem wittZeroEvaluation_universal (b : W₂ (ZMod 2)) :
    W₂.map (wittZeroEvaluation (A := A) b).toRingHom (wittUniversal 0) = wittConstant b :=
  wittLift_universal _ _ _

noncomputable def wittZeroEval : WittAlgebra (0 : W₂ A) →ₐ[A] (W₂ (ZMod 2) → A) :=
  AlgHom.pi wittZeroEvaluation

omit [Nontrivial A] in
theorem wittZeroEval_apply (x : WittAlgebra (0 : W₂ A)) (b : W₂ (ZMod 2)) :
    wittZeroEval x b = wittZeroEvaluation b x := rfl

noncomputable def wittZeroInterpolation : (W₂ (ZMod 2) → A) →ₗ[A] WittAlgebra (0 : W₂ A) where
  toFun b :=
    algebraMap A (WittAlgebra (0 : W₂ A)) (b (W₂.pair 0 0)) * (1 - wittGeneratorZero 0) * (1 - wittGeneratorOne 0) +
    algebraMap A (WittAlgebra (0 : W₂ A)) (b (W₂.pair 0 1)) * (1 - wittGeneratorZero 0) * wittGeneratorOne 0 +
    algebraMap A (WittAlgebra (0 : W₂ A)) (b (W₂.pair 1 0)) * wittGeneratorZero 0 * (1 - wittGeneratorOne 0) +
    algebraMap A (WittAlgebra (0 : W₂ A)) (b (W₂.pair 1 1)) * wittGeneratorZero 0 * wittGeneratorOne 0
  map_add' b d := by
    simp only [Pi.add_apply, map_add]
    ring
  map_smul' r b := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
    ring

omit [Nontrivial A] in
theorem wittZeroEval_interpolation (b : W₂ (ZMod 2) → A) : wittZeroEval (wittZeroInterpolation b) = b := by
  funext d
  rcases wittF2_cases d with rfl | rfl | rfl | rfl <;>
    simp [wittZeroEval_apply, wittZeroInterpolation, map_add, map_mul, map_sub,
      wittZeroEvaluation_zero, wittZeroEvaluation_one]

theorem wittZeroInterpolation_eval :
    (wittZeroInterpolation (A := A)).comp wittZeroEval.toLinearMap = LinearMap.id := by
  apply (wittFourBasis (0 : W₂ A)).ext
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [wittFourBasis_apply, wittZeroInterpolation, wittZeroEval_apply,
      wittZeroEvaluation_zero, wittZeroEvaluation_one] <;> ring

noncomputable def wittZeroEquiv : WittAlgebra (0 : W₂ A) ≃ₐ[A] (W₂ (ZMod 2) → A) :=
  AlgEquiv.ofBijective wittZeroEval ⟨
    Function.LeftInverse.injective (show Function.LeftInverse wittZeroInterpolation wittZeroEval from
      fun x => DFunLike.congr_fun wittZeroInterpolation_eval x),
    Function.RightInverse.surjective wittZeroEval_interpolation⟩

theorem wittZeroEquiv_apply (x : WittAlgebra (0 : W₂ A)) (b : W₂ (ZMod 2)) :
    wittZeroEquiv x b = wittZeroEvaluation b x := rfl

end Suzuki
