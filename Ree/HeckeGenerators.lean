/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuadraticInduced

@[expose] public noncomputable section

/-! # Concrete tame and wild identities for quadratic Borel coinduction -/

namespace Ree

open ThreeGroup Matrix
open scoped Classical

noncomputable def matrixGroupTame (n : ℕ) : (ReeField n)ˣ →* ReeMatrixGroup n :=
  (matrixGroupBorel n).comp (borelTame n)

@[simp] theorem matrixGroupTame_val (n : ℕ) (t : (ReeField n)ˣ) :
    (matrixGroupTame n t : GL (Fin 7) (ReeField n)) = klmTameGL n t :=
  klmBorelGL_tame n t

theorem matrixGroupBorel_wild_tame (n : ℕ) (b : BorelGroup n) :
    matrixGroupBorel n b = matrixGroupWild n b.left * matrixGroupTame n b.right := by
  change matrixGroupBorel n b =
    matrixGroupBorel n (borelWild n b.left) * matrixGroupBorel n (borelTame n b.right)
  rw [← map_mul]
  congr 1
  exact (SemidirectProduct.inl_left_mul_inr_right b).symm

theorem matrixGroupTame_wild (n : ℕ) (t : (ReeField n)ˣ) (u : ThreeGroup n (ReeField n)) :
    matrixGroupTame n t * matrixGroupWild n u =
      matrixGroupWild n (scaleAut t u) * matrixGroupTame n t := by
  apply Subtype.ext
  simpa only [Subgroup.coe_mul,matrixGroupTame_val,matrixGroupWild_val] using
    klmTame_covariance n t u

theorem matrixGroupWild_tame (n : ℕ) (t : (ReeField n)ˣ) (u : ThreeGroup n (ReeField n)) :
    matrixGroupWild n u * matrixGroupTame n t =
      matrixGroupTame n t * matrixGroupWild n (scaleAut t⁻¹ u) := by
  rw [matrixGroupTame_wild]
  congr 2
  change u = scale (t : ReeField n) (scale (↑t⁻¹ : ReeField n) u)
  simp [scale_scale,scale_one]

theorem matrixGroupWeyl_tame (n : ℕ) (t : (ReeField n)ˣ) :
    matrixGroupWeyl n * matrixGroupTame n t = matrixGroupTame n t⁻¹ * matrixGroupWeyl n := by
  apply Subtype.ext
  simpa only [Subgroup.coe_mul,matrixGroupTame_val,matrixGroupWeyl_val,inv_inv] using
    (klmTame_weyl n t⁻¹).symm

variable (n : ℕ) {E : Type} [Field E] [Fintype (ReeField n)]

@[simp] theorem quadraticCoind_covariant_wild (f : QuadraticCoindV (E := E) n)
    (u : ThreeGroup n (ReeField n)) (x : ReeMatrixGroup n) :
    f.1 (matrixGroupWild n u * x) = f.1 x := by
  have hh := f.2 (borelWild n u) x
  simpa [borelQuadraticLine_apply,borelWild,matrixGroupWild] using hh

@[simp] theorem quadraticCoind_covariant_tame (f : QuadraticCoindV (E := E) n)
    (t : (ReeField n)ˣ) (x : ReeMatrixGroup n) :
    f.1 (matrixGroupTame n t * x) = (quadraticChar (ReeField n) (t : ReeField n) : E) * f.1 x := by
  exact f.2 (borelTame n t) x

end Ree
