/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.HeckeBruhat

@[expose] public noncomputable section

/-! # An exact quadratic relation with an unevaluated finite character sum

The coefficient is defined from the Bruhat coordinates. Evaluation of
that integer is a further theorem, not a hypothesis of this relation.
-/

namespace Ree

open Representation ThreeGroup
open scoped BigOperators Classical

variable (n : ℕ) {E : Type} [Field E] [Fintype (ReeField n)]

noncomputable local instance heckeSquareWildFintype : Fintype (ThreeGroup n (ReeField n)) :=
  Fintype.ofEquiv (ReeField n × ReeField n × ReeField n) ThreeGroup.equivProd.symm

noncomputable def quadraticHeckeCoefficient (u : ThreeGroup n (ReeField n)) : ℤ :=
  quadraticChar (ReeField n) ((oppositeBruhatBorel n u).right : ReeField n)

noncomputable def quadraticHeckeParameter : ℤ :=
  ∑ u ∈ Finset.univ.erase (1 : ThreeGroup n (ReeField n)), quadraticHeckeCoefficient n u

theorem quadraticHecke_inner_one (f : QuadraticCoindV (E := E) n) (x : ReeMatrixGroup n) :
    (∑ v : ThreeGroup n (ReeField n),
      f.1 (matrixGroupWeyl n * matrixGroupWild n 1 * matrixGroupWeyl n * matrixGroupWild n v * x)) =
      (q n^3 : E) * f.1 x := by
  simp only [map_one,mul_one,matrixGroupWeyl_sq,one_mul,quadraticCoind_covariant_wild,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card,threeGroup_card,Nat.cast_pow]

theorem quadraticHecke_inner_nontrivial (f : QuadraticCoindV (E := E) n)
    (u : ThreeGroup n (ReeField n)) (hu : u ≠ 1) (x : ReeMatrixGroup n) :
    (∑ v : ThreeGroup n (ReeField n),
      f.1 (matrixGroupWeyl n * matrixGroupWild n u * matrixGroupWeyl n * matrixGroupWild n v * x)) =
      (quadraticHeckeCoefficient n u : E) * quadraticHeckeFun n f x := by
  obtain ⟨p,hp⟩ := oppositeBruhat_normal_form n u hu
  calc
    _ = ∑ v : ThreeGroup n (ReeField n), (quadraticHeckeCoefficient n u : E) *
        f.1 (matrixGroupWeyl n * matrixGroupWild n (p*v) * x) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [hp]
      simp only [mul_assoc,map_mul]
      rw [f.2,borelQuadraticLine_apply]
      rfl
    _ = _ := by
      rw [← Finset.mul_sum]
      apply congrArg ((quadraticHeckeCoefficient n u : E) * ·)
      exact _root_.Equiv.sum_comp (Equiv.mulLeft p)
        (fun v => f.1 (matrixGroupWeyl n * matrixGroupWild n v * x))

theorem quadraticHecke_square_apply (f : QuadraticCoindV (E := E) n) (x : ReeMatrixGroup n) :
    (quadraticHeckeLinear n (quadraticHeckeLinear n f)).1 x =
      (q n^3 : E) * f.1 x + (quadraticHeckeParameter n : E) * (quadraticHeckeLinear n f).1 x := by
  change (∑ u : ThreeGroup n (ReeField n), ∑ v : ThreeGroup n (ReeField n),
    f.1 (matrixGroupWeyl n * matrixGroupWild n v * (matrixGroupWeyl n * matrixGroupWild n u * x))) = _
  rw [Finset.sum_comm]
  simp only [← mul_assoc]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ThreeGroup n (ReeField n))),
    quadraticHecke_inner_one]
  apply congrArg ((q n^3 : E) * f.1 x + ·)
  calc
    _ = ∑ u ∈ Finset.univ.erase (1 : ThreeGroup n (ReeField n)),
        (quadraticHeckeCoefficient n u : E) * quadraticHeckeFun n f x := by
      apply Finset.sum_congr rfl
      intro u hu
      exact quadraticHecke_inner_nontrivial n f u (Finset.mem_erase.mp hu).1 x
    _ = _ := by
      rw [← Finset.sum_mul]
      simp only [quadraticHeckeParameter,Int.cast_sum,quadraticHeckeLinear_apply]

theorem quadraticHecke_square :
    (quadraticHeckeLinear (E := E) n).comp (quadraticHeckeLinear n) =
      (q n^3 : E) • LinearMap.id + (quadraticHeckeParameter n : E) • quadraticHeckeLinear n := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  exact quadraticHecke_square_apply n f x

end Ree
