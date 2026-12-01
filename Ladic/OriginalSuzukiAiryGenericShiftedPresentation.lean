/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryFirstInfinityDVR
import Suzuki.ASAlgebraTranslation

/-! The exact original rational Witt function-field presentation, with its
second generator shifted before the infinity normalization. This is an
isomorphism of presented algebras, retaining the first stage. -/
noncomputable section
namespace Suzuki
open Polynomial
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

def originalAiryGenericWittPhase (n : ℕ) (a : K) : W₂ (RatFunc K) :=
  W₂.map (algebraMap K[X] (RatFunc K)) (actualAiryParameterPhase n a)

abbrev OriginalAiryGenericFirstStage (K : Type) [Field K] (n : ℕ) (a : K) :=
  ASAlgebra ((originalAiryGenericWittPhase n a).coeff 0)

def originalAiryGenericSecondShift (n : ℕ) (a : K) : OriginalAiryGenericFirstStage K n a :=
  asGenerator ((originalAiryGenericWittPhase n a).coeff 0) ^ (h n + 1) +
    asGenerator ((originalAiryGenericWittPhase n a).coeff 0) ^ 2

def originalAiryGenericShiftedParameter (n : ℕ) (a : K) : OriginalAiryGenericFirstStage K n a :=
  asGenerator ((originalAiryGenericWittPhase n a).coeff 0) ^ (h n + 1) +
    asGenerator ((originalAiryGenericWittPhase n a).coeff 0) ^ (2 * h n + 1) +
    algebraMap (RatFunc K) (OriginalAiryGenericFirstStage K n a)
      (algebraMap K[X] (RatFunc K) (C a * X))

theorem originalAiryGenericSecondParameter_coboundary (n : ℕ) (a : K) :
    wittSecondParameter (originalAiryGenericWittPhase n a) =
      originalAiryGenericShiftedParameter n a + originalAiryGenericSecondShift n a ^ 2 +
        originalAiryGenericSecondShift n a := by
  let f := originalAiryGenericWittPhase n a
  let A := OriginalAiryGenericFirstStage K n a
  let m := algebraMap (RatFunc K) A
  let r : A := asGenerator (f.coeff 0)
  let y : RatFunc K := algebraMap K[X] (RatFunc K) (X ^ e n)
  let z : RatFunc K := algebraMap K[X] (RatFunc K) (C a * X)
  have h₀ : f.coeff 0 = y := originalAiryFirstAS_actual_parameter n a
  have hr : r ^ 2 + r = m y :=
    (asGenerator_equation (f.coeff 0)).trans (congrArg m h₀)
  have hf : f = Q n y + W₂.pair 0 z := by
    dsimp only [f, originalAiryGenericWittPhase, actualAiryParameterPhase]
    rw [map_add, map_Q, W₂.map_pair, map_zero]
  have hm : W₂.map m f = Q n (m y) + W₂.pair 0 (m z) := by
    rw [hf, map_add, map_Q, W₂.map_pair, map_zero]
  rw [← hr, Q_artinSchreier_exact] at hm
  have h₁ := congrArg (fun w : W₂ A => w.coeff 1) hm
  simp only [scalarCorrection, W₂.artinSchreier_pair, W₂.pair_add_charTwo,
    zero_add, add_zero, mul_zero, zero_mul] at h₁
  change m (f.coeff 1) = r ^ (h n + 1) + r ^ (2 * h n + 1) +
    ((r ^ (h n + 1) + r ^ 2) ^ 2 + (r ^ (h n + 1) + r ^ 2) + r ^ 2 + r ^ 3) + m z at h₁
  change m (f.coeff 1) - r ^ 2 - r ^ 3 =
    (r ^ (h n + 1) + r ^ (2 * h n + 1) + m z) +
      (r ^ (h n + 1) + r ^ 2) ^ 2 + (r ^ (h n + 1) + r ^ 2)
  rw [h₁]
  ring

def originalAiryGenericShiftedPresentation (n : ℕ) (a : K) :
    WittAlgebra (originalAiryGenericWittPhase n a) ≃ₐ[OriginalAiryGenericFirstStage K n a]
      ASAlgebra (originalAiryGenericShiftedParameter n a) :=
  asCoboundaryEquiv (wittSecondParameter (originalAiryGenericWittPhase n a))
    (originalAiryGenericShiftedParameter n a) (originalAiryGenericSecondShift n a)
    (originalAiryGenericSecondParameter_coboundary n a)

theorem originalAiryGenericShiftedPresentation_second (n : ℕ) (a : K) :
    originalAiryGenericShiftedPresentation n a
      (wittGeneratorOne (originalAiryGenericWittPhase n a)) =
      asGenerator (originalAiryGenericShiftedParameter n a) +
        algebraMap (OriginalAiryGenericFirstStage K n a)
          (ASAlgebra (originalAiryGenericShiftedParameter n a)) (originalAiryGenericSecondShift n a) :=
  asCoboundaryEquiv_generator _ _ _ _

theorem originalAiryGenericShiftedPresentation_first (n : ℕ) (a : K) :
    originalAiryGenericShiftedPresentation n a
      (wittGeneratorZero (originalAiryGenericWittPhase n a)) =
      algebraMap (OriginalAiryGenericFirstStage K n a)
        (ASAlgebra (originalAiryGenericShiftedParameter n a))
        (asGenerator ((originalAiryGenericWittPhase n a).coeff 0)) :=
  (originalAiryGenericShiftedPresentation n a).commutes _

end Suzuki
