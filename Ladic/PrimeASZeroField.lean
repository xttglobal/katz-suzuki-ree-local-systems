/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimeASTranslation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! # Splitting the zero Artin–Schreier algebra over the prime field

Evaluation at every prime-field element is injective on the canonical
degree-less-than-p representatives. Equal finite dimensions then make it
an algebra isomorphism to the ring of functions on the prime field.
-/

namespace Ladic

open Polynomial Module

variable (p : ℕ) [Fact p.Prime]

noncomputable def primeASZeroFieldEval :
    PrimeASAlgebra p (0 : ZMod p) →ₐ[ZMod p] (ZMod p → ZMod p) :=
  AlgHom.pi fun c => primeASLift p 0 c (by simp)

theorem primeASZeroFieldEval_mk (f : (ZMod p)[X]) (c : ZMod p) :
    primeASZeroFieldEval p (AdjoinRoot.mk (primeASPolynomial p 0) f) c = f.eval c := by
  simp [primeASZeroFieldEval, primeASLift, AdjoinRoot.liftAlgHom_mk]

theorem primeASZeroFieldEval_eq_zero (x : PrimeASAlgebra p (0 : ZMod p))
    (hx : primeASZeroFieldEval p x = 0) : x = 0 := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  let F := primeASPolynomial p (0 : ZMod p)
  have hm : AdjoinRoot.mk F (f %ₘ F) = AdjoinRoot.mk F f :=
    AdjoinRoot.mk_leftInverse (primeASPolynomial_monic p 0) (AdjoinRoot.mk F f)
  have hF : F ≠ 1 := by
    intro h
    have he := congrArg Polynomial.natDegree h
    rw [primeASPolynomial_natDegree, natDegree_one] at he
    exact (Fact.out : p.Prime).ne_zero he
  have hd : (f %ₘ F).natDegree < Fintype.card (ZMod p) := by
    simpa only [F, primeASPolynomial_natDegree, ZMod.card] using
      natDegree_modByMonic_lt f (primeASPolynomial_monic p 0) hF
  have hz : f %ₘ F = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id (fun c => by
      rw [← primeASZeroFieldEval_mk, hm, hx]
      rfl) hd
  rw [← hm, hz, map_zero]

theorem primeASZeroFieldEval_injective : Function.Injective (primeASZeroFieldEval p) := by
  intro x y h
  apply sub_eq_zero.mp
  exact primeASZeroFieldEval_eq_zero p (x-y) (by rw [map_sub,h,sub_self])

theorem primeASZeroFieldEval_bijective : Function.Bijective (primeASZeroFieldEval p) := by
  have hd : finrank (ZMod p) (PrimeASAlgebra p (0 : ZMod p)) =
      finrank (ZMod p) (ZMod p → ZMod p) := by
    rw [primeASAlgebra_finrank]
    simp
  exact ⟨primeASZeroFieldEval_injective p,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f := (primeASZeroFieldEval p).toLinearMap)).mp
      (primeASZeroFieldEval_injective p)⟩

noncomputable def primeASZeroFieldEquiv :
    PrimeASAlgebra p (0 : ZMod p) ≃ₐ[ZMod p] (ZMod p → ZMod p) :=
  AlgEquiv.ofBijective (primeASZeroFieldEval p) (primeASZeroFieldEval_bijective p)

theorem primeASZeroFieldEquiv_generator (c : ZMod p) :
    primeASZeroFieldEquiv p (primeASGenerator p 0) c = c :=
  primeASLift_generator p 0 c (by simp)

end Ladic
