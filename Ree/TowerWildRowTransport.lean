/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.KLMWildRowComparison

@[expose] public section

namespace Ree.CoordinateChange

variable {K L : Type*} [Field K] [Field L]

theorem map_wildRowMatrix (f : K →+* L) (n : ℕ) (r u v : K) :
    (wildRowMatrix n r u v).map f = wildRowMatrix n (f r) (f u) (f v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wildRowMatrix, auxiliary₈, auxiliary₇, auxiliary₆, auxiliary₅,
      auxiliary₄, auxiliaryV, auxiliary₃, auxiliary₂, auxiliary₁,
      map_add, map_sub, map_neg, map_mul, map_pow]

variable [CharP K 3]

/-- The concrete KLM comparison holds on arbitrary solution coordinates after
embedding the finite constants, not just on finite-field points. -/
theorem involutionRow_wild_klm (n : ℕ) (c : ReeField n →+* K)
    (g : ThreeGroup n (ReeField n)) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) :
    involutionRow n (wild n (c g.A) (c g.B) (c g.C) x) =
      Matrix.vecMul (involutionRow n x)
        ((klmWildMatrixHom n g⁻¹).map (c.comp (frobenius (ReeField n) 3))) := by
  classical
  letI := Fintype.ofFinite (ReeField n)
  have hf (z : ReeField n) : (c z) ^ q n = c z := by
    rw [← map_pow]
    congr 1
    simpa only [Fintype.card_eq_nat_card, reeField_card] using FiniteField.pow_card z
  rw [involutionRow_wild n S (c g.A) (c g.B) (c g.C) x (hf g.A) (hf g.B) (hf g.C) hx,
    ← map_wildRowMatrix, wildRowMatrix_klmWild_inverse]
  rfl

end Ree.CoordinateChange
