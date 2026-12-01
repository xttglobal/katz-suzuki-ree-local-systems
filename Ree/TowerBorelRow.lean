/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerWildRowTransport
public import Ree.TowerTameRowTransport

@[expose] public section

namespace Ree

theorem klmBorel_inverse_factors (n : ℕ) (g : BorelGroup n) :
    (klmBorelGL n g⁻¹ : Matrix (Fin 7) (Fin 7) (ReeField n)) =
      (klmTameGL n g.right⁻¹ : Matrix (Fin 7) (Fin 7) (ReeField n)) *
        klmWildMatrixHom n g.left⁻¹ := by
  have he : klmBorelGL n g⁻¹ = klmTameGL n g.right⁻¹ * klmWildGL n g.left⁻¹ := by
    rw [map_inv, klmBorelGL_apply, mul_inv_rev, map_inv, map_inv]
  exact congrArg Units.val he

namespace CoordinateChange

variable {K : Type*} [Field K] [CharP K 3]

theorem involutionRow_borel_klm (n : ℕ) (c : ReeField n →+* K)
    (g : CoordinateBorelGroup n) (S : K) (x : Coordinates K) (hx : IsSolution n S x) :
    involutionRow n (CoordinateBorelGroup.action c g x) =
      (c g.right.val) ^ (3 * h n + 2) • Matrix.vecMul (involutionRow n x)
        ((klmBorelGL n g⁻¹ : Matrix (Fin 7) (Fin 7) (ReeField n)).map
          (c.comp (frobenius (ReeField n) 3))) := by
  classical
  letI := Fintype.ofFinite (ReeField n)
  have ha : (c g.right.val) ^ q n = c g.right.val := by
    rw [← map_pow]
    congr 1
    simpa only [Fintype.card_eq_nat_card, reeField_card] using
      FiniteField.pow_card (g.right.val : ReeField n)
  rw [CoordinateBorelGroup.action,
    involutionRow_wild_klm n c g.left (c g.right.val * S) (tame n (c g.right.val) x)
      (tame_solution n S (c g.right.val) x ha hx),
    involutionRow_tame_klm n c g.right S x hx,
    Matrix.smul_vecMul, Matrix.vecMul_vecMul, klmBorel_inverse_factors, Matrix.map_mul]

theorem involutionRow_borel_projective (n : ℕ) (c : ReeField n →+* K)
    (g : CoordinateBorelGroup n) (S : K) (x : Coordinates K) (hx : IsSolution n S x) :
    ∃ a : K, a ≠ 0 ∧ involutionRow n (CoordinateBorelGroup.action c g x) =
      a • Matrix.vecMul (involutionRow n x)
        ((klmBorelGL n g⁻¹ : Matrix (Fin 7) (Fin 7) (ReeField n)).map
          (c.comp (frobenius (ReeField n) 3))) :=
  ⟨(c g.right.val) ^ (3 * h n + 2),
    pow_ne_zero _ ((map_ne_zero c).mpr g.right.ne_zero),
    involutionRow_borel_klm n c g S x hx⟩

end CoordinateChange
end Ree
