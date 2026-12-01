/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.HeckeGenerators

@[expose] public noncomputable section

/-! # The Weyl-sum operator on the quadratic Borel coinduced representation

The operator and its full-group equivariance are constructed here.
-/

namespace Ree

open Representation ThreeGroup
open scoped BigOperators Classical

variable (n : ℕ) {E : Type} [Field E] [Fintype (ReeField n)]

noncomputable local instance heckeWildFintype : Fintype (ThreeGroup n (ReeField n)) :=
  Fintype.ofEquiv (ReeField n × ReeField n × ReeField n) ThreeGroup.equivProd.symm

noncomputable def quadraticHeckeFun (f : QuadraticCoindV (E := E) n) (x : ReeMatrixGroup n) : E :=
  ∑ u : ThreeGroup n (ReeField n), f.1 (matrixGroupWeyl n * matrixGroupWild n u * x)

theorem quadraticHeckeFun_wild (f : QuadraticCoindV (E := E) n)
    (p : ThreeGroup n (ReeField n)) (x : ReeMatrixGroup n) :
    quadraticHeckeFun n f (matrixGroupWild n p * x) = quadraticHeckeFun n f x := by
  unfold quadraticHeckeFun
  refine Fintype.sum_equiv (Equiv.mulRight p) _ _ ?_
  intro u
  change f.1 (matrixGroupWeyl n * matrixGroupWild n u * (matrixGroupWild n p * x)) =
    f.1 (matrixGroupWeyl n * matrixGroupWild n (u*p) * x)
  simp only [map_mul,mul_assoc]

theorem quadraticHeckeFun_tame (f : QuadraticCoindV (E := E) n)
    (t : (ReeField n)ˣ) (x : ReeMatrixGroup n) :
    quadraticHeckeFun n f (matrixGroupTame n t * x) =
      (quadraticChar (ReeField n) (t : ReeField n) : E) * quadraticHeckeFun n f x := by
  unfold quadraticHeckeFun
  have ht : quadraticChar (ReeField n) (↑t⁻¹ : ReeField n) = quadraticChar (ReeField n) (t : ReeField n) := by
    rw [Units.val_inv_eq_inv_val,← MulChar.inv_apply']
    exact congrArg (fun χ : MulChar (ReeField n) ℤ => χ (t : ReeField n))
      (quadraticChar_isQuadratic (F := ReeField n)).inv
  calc
    _ = ∑ u : ThreeGroup n (ReeField n),
        (quadraticChar (ReeField n) (t : ReeField n) : E) *
          f.1 (matrixGroupWeyl n * matrixGroupWild n (scaleAut t⁻¹ u) * x) := by
      apply Finset.sum_congr rfl
      intro u _
      have he : matrixGroupWeyl n * matrixGroupWild n u * (matrixGroupTame n t * x) =
          matrixGroupTame n t⁻¹ * (matrixGroupWeyl n * matrixGroupWild n (scaleAut t⁻¹ u) * x) := by
        calc
          _ = matrixGroupWeyl n * (matrixGroupWild n u * matrixGroupTame n t) * x := by simp only [mul_assoc]
          _ = _ := by rw [matrixGroupWild_tame,← mul_assoc,matrixGroupWeyl_tame]; simp only [mul_assoc]
      rw [he,quadraticCoind_covariant_tame,ht]
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg (fun z : E => (quadraticChar (ReeField n) (t : ReeField n) : E) * z)
        ((scaleAut t⁻¹).toEquiv.sum_comp
          (fun u => f.1 (matrixGroupWeyl n * matrixGroupWild n u * x)))

theorem quadraticHeckeFun_covariant (f : QuadraticCoindV (E := E) n)
    (b : BorelGroup n) (x : ReeMatrixGroup n) :
    quadraticHeckeFun n f (matrixGroupBorel n b * x) =
      borelQuadraticLine (E := E) n b (quadraticHeckeFun n f x) := by
  rw [matrixGroupBorel_wild_tame,mul_assoc,quadraticHeckeFun_wild,quadraticHeckeFun_tame,
    borelQuadraticLine_apply]

noncomputable def quadraticHeckeLinear : QuadraticCoindV (E := E) n →ₗ[E] QuadraticCoindV (E := E) n where
  toFun f := ⟨quadraticHeckeFun n f,quadraticHeckeFun_covariant n f⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    exact Finset.sum_add_distrib
  map_smul' c f := by
    apply Subtype.ext
    funext x
    exact (Finset.mul_sum _ _ _).symm

@[simp] theorem quadraticHeckeLinear_apply (f : QuadraticCoindV (E := E) n) (x : ReeMatrixGroup n) :
    (quadraticHeckeLinear n f).1 x = quadraticHeckeFun n f x := rfl

noncomputable def quadraticHecke : (quadraticCoind (E := E) n).IntertwiningMap (quadraticCoind n) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap (quadraticCoind n) (quadraticCoind n)
    (quadraticHeckeLinear n) (by
    intro g f
    apply Subtype.ext
    funext x
    simp only [quadraticHeckeLinear_apply,quadraticCoind_apply,quadraticHeckeFun,mul_assoc])

end Ree
