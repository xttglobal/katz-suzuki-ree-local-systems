/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.LaurentWildTameAutomorphisms
import Ladic.NativeFrobeniusTraceScalar
import Ladic.RingHomTranslatedLangPhase

/- All translated scalar trivializations are elements of the same
original three-equation Laurent field. This proves the algebraic scalar
membership clause without claiming a stationary-phase comparison. -/
noncomputable section
namespace Ree.LaurentTower
open CoordinateChange Ladic
set_option autoImplicit false
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def originalLaurentTranslatedV (n : ℕ) (a : FiniteConstants n) : Extension n :=
  (coordinates n).V + 2 * constantEmbedding n a ^ h n * (coordinates n).U +
    constantEmbedding n a ^ (2 * h n) * (coordinates n).R

theorem originalLaurentTranslatedV_equation (n : ℕ) (a : FiniteConstants n) :
    originalLaurentTranslatedV n a ^ q n - originalLaurentTranslatedV n a =
      ((coordinates n).R + constantEmbedding n a) ^ (2 * h n) * pole n := by
  exact ringHomTranslatedLangPhase (iterateFrobenius (Extension n) 3 (2 * n + 1))
    (coordinates n).R (coordinates n).U (coordinates n).V (constantEmbedding n a)
    (pole n) (h n) (equations n).1 (equations n).2.1 (equations n).2.2
    (constant_pow_q n a) ((iterateFrobenius (Extension n) 3 n).map_add _ _)

def originalLaurentTranslatedScalarPrimitive (n : ℕ) (lam a : FiniteConstants n) :
    Extension n :=
  nativeFrobeniusTraceScalar (2 * n + 1)
    (constantEmbedding n lam * originalLaurentTranslatedV n a)

theorem originalLaurentTranslatedScalarPrimitive_equation (n : ℕ)
    (lam a : FiniteConstants n) :
    originalLaurentTranslatedScalarPrimitive n lam a ^ 3 -
      originalLaurentTranslatedScalarPrimitive n lam a =
        constantEmbedding n lam *
          ((coordinates n).R + constantEmbedding n a) ^ (2 * h n) * pole n := by
  unfold originalLaurentTranslatedScalarPrimitive
  rw [nativeFrobeniusTraceScalar_equation]
  change (constantEmbedding n lam * originalLaurentTranslatedV n a) ^ q n -
    constantEmbedding n lam * originalLaurentTranslatedV n a = _
  rw [mul_pow, constant_pow_q, ← mul_sub, originalLaurentTranslatedV_equation]
  exact (mul_assoc _ _ _).symm

/-- Every translated scalar has a prime-degree AS root in this one field;
the witness is its explicit finite Frobenius sum. -/
theorem originalLaurent_allTranslatedScalars_split (n : ℕ)
    (lam a : FiniteConstants n) :
    ∃ z : Extension n, z ^ 3 - z =
      constantEmbedding n lam *
        ((coordinates n).R + constantEmbedding n a) ^ (2 * h n) * pole n :=
  ⟨originalLaurentTranslatedScalarPrimitive n lam a,
    originalLaurentTranslatedScalarPrimitive_equation n lam a⟩

end Ree.LaurentTower
