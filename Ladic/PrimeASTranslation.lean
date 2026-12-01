/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimeASAlgebra
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Abel

@[expose] public section

/-! # The prime-field deck translations of an Artin–Schreier algebra -/

namespace Ladic

variable (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [Nontrivial A] [CharP A p]

noncomputable def primeASConstant : ZMod p →+* A := ZMod.castHom (dvd_refl p) A

omit [Nontrivial A] in
theorem primeASConstant_pow (c : ZMod p) : (primeASConstant p (A := A) c)^p = primeASConstant p c := by
  rw [← map_pow]
  congr 1
  simp

noncomputable def primeASDeck (a : A) (c : ZMod p) : PrimeASAlgebra p a →ₐ[A] PrimeASAlgebra p a :=
  primeASLift p a (primeASGenerator p a + algebraMap A _ (primeASConstant p c)) (by
    rw [add_pow_char, ← map_pow, primeASConstant_pow]
    linear_combination primeASGenerator_equation p a)

theorem primeASDeck_generator (a : A) (c : ZMod p) :
    primeASDeck p a c (primeASGenerator p a) =
      primeASGenerator p a + algebraMap A _ (primeASConstant p c) :=
  primeASLift_generator p a _ _

theorem primeASDeck_zero (a : A) : primeASDeck p a 0 = AlgHom.id A (PrimeASAlgebra p a) := by
  apply primeASAlgebra_hom_ext
  simp [primeASDeck_generator]

theorem primeASDeck_add (a : A) (c d : ZMod p) :
    primeASDeck p a (c+d) = (primeASDeck p a c).comp (primeASDeck p a d) := by
  apply primeASAlgebra_hom_ext
  change primeASDeck p a (c+d) (primeASGenerator p a) =
    primeASDeck p a c (primeASDeck p a d (primeASGenerator p a))
  rw [primeASDeck_generator, primeASDeck_generator]
  conv_rhs => rw [map_add]
  rw [AlgHom.commutes, primeASDeck_generator, map_add, map_add]
  abel

noncomputable def primeASDeckEquiv (a : A) (c : ZMod p) : PrimeASAlgebra p a ≃ₐ[A] PrimeASAlgebra p a :=
  AlgEquiv.ofAlgHom (primeASDeck p a c) (primeASDeck p a (-c))
    (by rw [← primeASDeck_add, add_neg_cancel, primeASDeck_zero])
    (by rw [← primeASDeck_add, neg_add_cancel, primeASDeck_zero])

theorem primeASDeckEquiv_generator (a : A) (c : ZMod p) :
    primeASDeckEquiv p a c (primeASGenerator p a) =
      primeASGenerator p a + algebraMap A _ (primeASConstant p c) :=
  primeASDeck_generator p a c

noncomputable def primeASDeckAction (a : A) :
    Multiplicative (ZMod p) →* (PrimeASAlgebra p a ≃ₐ[A] PrimeASAlgebra p a) where
  toFun c := primeASDeckEquiv p a c.toAdd
  map_one' := by
    apply AlgEquiv.ext
    intro x
    exact congrArg (fun f : PrimeASAlgebra p a →ₐ[A] PrimeASAlgebra p a => f x)
      (primeASDeck_zero p a)
  map_mul' c d := by
    apply AlgEquiv.ext
    intro x
    exact congrArg (fun f : PrimeASAlgebra p a →ₐ[A] PrimeASAlgebra p a => f x)
      (primeASDeck_add p a c.toAdd d.toAdd)

theorem primeASDeckAction_injective (a : A) : Function.Injective (primeASDeckAction p a) := by
  intro c d h
  have he := congrArg (fun f : PrimeASAlgebra p a ≃ₐ[A] PrimeASAlgebra p a => f (primeASGenerator p a)) h
  change primeASDeckEquiv p a c.toAdd (primeASGenerator p a) =
    primeASDeckEquiv p a d.toAdd (primeASGenerator p a) at he
  rw [primeASDeckEquiv_generator, primeASDeckEquiv_generator, add_left_cancel_iff] at he
  have hc := primeASAlgebra_base_injective p a he
  exact congrArg Multiplicative.ofAdd ((primeASConstant p (A := A)).injective hc)

end Ladic
