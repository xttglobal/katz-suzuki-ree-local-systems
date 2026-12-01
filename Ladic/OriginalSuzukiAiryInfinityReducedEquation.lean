/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SuzukiActualAiryFamily
import Suzuki.QuadraticASPresentation

/-! The original Airy Witt generators, after the explicit second
coordinate shift. This retains the source coordinate and linear parameter
and gives the odd leading exponent required for the infinity calculation. -/
noncomputable section
namespace Suzuki
open Polynomial
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

def originalAiryInfinityShiftedGenerator (n : ℕ) (a : K) :
    WittAlgebra (actualAiryParameterPhase n a) :=
  let u := wittGeneratorZero (actualAiryParameterPhase n a)
  wittGeneratorOne (actualAiryParameterPhase n a) + (u ^ (h n + 1) + u ^ 2)

theorem originalAiryInfinityShiftedGenerator_equation (n : ℕ) (a : K) :
    originalAiryInfinityShiftedGenerator n a ^ 2 +
        originalAiryInfinityShiftedGenerator n a =
      wittGeneratorZero (actualAiryParameterPhase n a) ^ (h n + 1) +
        wittGeneratorZero (actualAiryParameterPhase n a) ^ (2 * h n + 1) +
        algebraMap K[X] (WittAlgebra (actualAiryParameterPhase n a)) (C a * X) := by
  let f := actualAiryParameterPhase n a
  let u := wittGeneratorZero f
  let v := wittGeneratorOne f
  let m := algebraMap K[X] (WittAlgebra f)
  have hf₀ : f.coeff 0 = X ^ e n := by
    simp only [f, actualAiryParameterPhase, Q, W₂.add_coeff_zero,
      W₂.pair_zero_coeff, add_zero]
  have hu : u ^ 2 + u = m (X ^ e n) :=
    (wittGeneratorZero_equation f).trans (congrArg m hf₀)
  have hm : W₂.map m f = Q n (m (X ^ e n)) + W₂.pair 0 (m (C a * X)) := by
    change W₂.map m (Q n (X ^ e n) + W₂.pair 0 (C a * X)) = _
    rw [map_add, map_Q, W₂.map_pair, map_zero]
  have hw := wittUniversal_equation f
  rw [hm] at hw
  rw [← hu, Q_artinSchreier_exact] at hw
  have h₁ := congrArg (fun w : W₂ (WittAlgebra f) => w.coeff 1) hw
  simp only [wittUniversal, scalarCorrection, W₂.artinSchreier_pair,
    W₂.pair_add_charTwo, zero_add, add_zero, zero_mul, mul_zero] at h₁
  change v ^ 2 + v + u ^ 2 + u ^ 3 =
    u ^ (h n + 1) + u ^ (2 * h n + 1) +
      ((u ^ (h n + 1) + u ^ 2) ^ 2 + (u ^ (h n + 1) + u ^ 2) +
        u ^ 2 + u ^ 3) + m (C a * X) at h₁
  change (v + (u ^ (h n + 1) + u ^ 2)) ^ 2 +
      (v + (u ^ (h n + 1) + u ^ 2)) =
    u ^ (h n + 1) + u ^ (2 * h n + 1) + m (C a * X)
  let c := u ^ (h n + 1) + u ^ 2
  let P := u ^ (h n + 1) + u ^ (2 * h n + 1)
  have hs : v ^ 2 + v = P + (c ^ 2 + c) + m (C a * X) := by
    dsimp only [P, c]
    linear_combination h₁
  change (v + c) ^ 2 + (v + c) = P + m (C a * X)
  calc
    _ = (v ^ 2 + v) + (c ^ 2 + c) := by rw [CharTwo.add_sq]; ring
    _ = (P + (c ^ 2 + c) + m (C a * X)) + (c ^ 2 + c) :=
      congrArg (fun z => z + (c ^ 2 + c)) hs
    _ = P + m (C a * X) := by
      rw [show (P + (c ^ 2 + c) + m (C a * X)) + (c ^ 2 + c) =
        (P + m (C a * X)) + ((c ^ 2 + c) + (c ^ 2 + c)) by ring,
        CharTwo.add_self_eq_zero, add_zero]

end Suzuki
