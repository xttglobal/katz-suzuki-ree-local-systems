/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.QuadraticKummerDeck
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

@[expose] public section

/-! # Splitting the unit-parameter quadratic algebra over F_3
Evaluation at the two integer signs is an isomorphism, by interpolation
and the equality of finite dimensions.
-/

namespace Ladic

open Polynomial Module

noncomputable def quadraticKummerOneFieldEval :
    QuadraticKummerAlgebra (1 : ZMod 3) →ₐ[ZMod 3] (ℤˣ → ZMod 3) :=
  AlgHom.pi fun c => quadraticKummerLift 1 ((c : ℤ) : ZMod 3) (quadraticSign_sq c)

theorem quadraticKummerOneFieldEval_mk (f : (ZMod 3)[X]) (c : ℤˣ) :
    quadraticKummerOneFieldEval (AdjoinRoot.mk (quadraticKummerPolynomial 1) f) c = f.eval ((c : ℤ) : ZMod 3) := by
  simp [quadraticKummerOneFieldEval, quadraticKummerLift, AdjoinRoot.liftAlgHom_mk]

theorem quadraticKummerOneFieldEval_eq_zero (x : QuadraticKummerAlgebra (1 : ZMod 3))
    (hx : quadraticKummerOneFieldEval x = 0) : x = 0 := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  let F := quadraticKummerPolynomial (1 : ZMod 3)
  have hm : AdjoinRoot.mk F (f %ₘ F) = AdjoinRoot.mk F f :=
    AdjoinRoot.mk_leftInverse (quadraticKummerPolynomial_monic 1) (AdjoinRoot.mk F f)
  have hF : F ≠ 1 := by
    intro h
    have he := congrArg Polynomial.natDegree h
    rw [quadraticKummerPolynomial_natDegree, natDegree_one] at he
    norm_num at he
  have hd : (f %ₘ F).natDegree < Fintype.card ℤˣ := by
    simpa only [F, quadraticKummerPolynomial_natDegree, Fintype.card_units_int] using
      natDegree_modByMonic_lt f (quadraticKummerPolynomial_monic 1) hF
  have hz : f %ₘ F = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun c : ℤˣ => ((c : ℤ) : ZMod 3)) (fun u v h => by
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl <;> norm_num at h ⊢ <;> exact absurd h (by decide)) (fun c => by
      rw [← quadraticKummerOneFieldEval_mk, hm, hx]
      rfl) hd
  rw [← hm, hz, map_zero]

theorem quadraticKummerOneFieldEval_injective : Function.Injective (quadraticKummerOneFieldEval) := by
  intro x y h
  apply sub_eq_zero.mp
  exact quadraticKummerOneFieldEval_eq_zero (x-y) (by rw [map_sub,h,sub_self])

theorem quadraticKummerOneFieldEval_bijective : Function.Bijective (quadraticKummerOneFieldEval) := by
  have hd : finrank (ZMod 3) (QuadraticKummerAlgebra (1 : ZMod 3)) =
      finrank (ZMod 3) (ℤˣ → ZMod 3) := by
    rw [quadraticKummerAlgebra_finrank]
    simp
  exact ⟨quadraticKummerOneFieldEval_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f := (quadraticKummerOneFieldEval).toLinearMap)).mp
      (quadraticKummerOneFieldEval_injective)⟩

noncomputable def quadraticKummerOneFieldEquiv :
    QuadraticKummerAlgebra (1 : ZMod 3) ≃ₐ[ZMod 3] (ℤˣ → ZMod 3) :=
  AlgEquiv.ofBijective (quadraticKummerOneFieldEval) (quadraticKummerOneFieldEval_bijective)

theorem quadraticKummerOneFieldEquiv_generator (c : ℤˣ) :
    quadraticKummerOneFieldEquiv (quadraticKummerGenerator 1) c = ((c : ℤ) : ZMod 3) :=
  quadraticKummerLift_generator (1 : ZMod 3) ((c : ℤ) : ZMod 3) (quadraticSign_sq c)

end Ladic
