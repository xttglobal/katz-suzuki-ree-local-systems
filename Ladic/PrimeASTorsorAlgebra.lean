/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimeASSolutionSplitting
public import Ladic.PrimeASBaseChange

@[expose] public section

/-! # The Artin–Schreier algebra torsor comparison
After base change to the covering algebra, evaluation on the p deck
translates is an isomorphism. The tensor formula identifies this explicit
splitting with the canonical Galois comparison.
-/

namespace Ladic
open scoped TensorProduct
variable (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [Nontrivial A] [CharP A p]

omit [Nontrivial A] in
theorem primeASConstant_natural {B : Type*} [CommRing B] [CharP B p]
    (f : A →+* B) (c : ZMod p) : f (primeASConstant p c) = primeASConstant p c :=
  RingHom.congr_fun (Subsingleton.elim (f.comp (primeASConstant p)) (primeASConstant p)) c

omit [Fact p.Prime] [Nontrivial A] [CharP A p] in
theorem primeASBaseChangeEquiv_tmul_eval {B : Type*} [CommRing B] [Algebra A B]
    {I : Type*} (a : A) (e : PrimeASAlgebra p (algebraMap A B a) ≃ₐ[B] (I → B))
    (x : B) (y : PrimeASAlgebra p a) (c : I) :
    ((primeASBaseChangeEquiv p a).trans e) (x ⊗ₜ[A] y) c =
      x * ((((Pi.evalAlgHom B (fun _ : I => B) c).comp e.toAlgHom).restrictScalars A).comp
        (primeASBaseChangeHom p a)) y := by
  let ev : PrimeASAlgebra p (algebraMap A B a) →ₐ[B] B :=
    (Pi.evalAlgHom B (fun _ : I => B) c).comp e.toAlgHom
  change ev (primeASTensorForward p a (x ⊗ₜ[A] y)) = _
  rw [primeASTensorForward, AlgHom.liftEquiv_tmul, map_smul]
  rfl

noncomputable def primeASTorsorComponent (a : A) (c : ZMod p) :
    PrimeASAlgebra p a →ₐ[A] PrimeASAlgebra p a :=
  (((Pi.evalAlgHom (PrimeASAlgebra p a) (fun _ : ZMod p => PrimeASAlgebra p a) c).comp
    (primeASSolutionEquiv p (algebraMap A (PrimeASAlgebra p a) a) (primeASGenerator p a)
      (primeASGenerator_equation p a)).toAlgHom).restrictScalars A).comp (primeASBaseChangeHom p a)

theorem primeASTorsorComponent_eq_deck (a : A) (c : ZMod p) :
    primeASTorsorComponent p a c = primeASDeck p a c := by
  apply primeASAlgebra_hom_ext
  change primeASSolutionEquiv p (algebraMap A (PrimeASAlgebra p a) a) (primeASGenerator p a)
    (primeASGenerator_equation p a)
      (primeASBaseChangeHom p a (primeASGenerator p a)) c = _
  rw [primeASBaseChangeHom_generator, primeASSolutionEquiv_generator, primeASDeck_generator,
    primeASConstant_natural]

noncomputable def primeASTorsorEquiv (a : A) :
    PrimeASAlgebra p a ⊗[A] PrimeASAlgebra p a ≃ₐ[PrimeASAlgebra p a]
      (ZMod p → PrimeASAlgebra p a) :=
  (primeASBaseChangeEquiv p a).trans
    (primeASSolutionEquiv p (algebraMap A (PrimeASAlgebra p a) a) (primeASGenerator p a)
      (primeASGenerator_equation p a))

theorem primeASTorsorEquiv_tmul (a : A) (x y : PrimeASAlgebra p a) (c : ZMod p) :
    primeASTorsorEquiv p a (x ⊗ₜ[A] y) c = x * primeASDeck p a c y := by
  calc
    _ = x * primeASTorsorComponent p a c y :=
      primeASBaseChangeEquiv_tmul_eval p a
        (primeASSolutionEquiv p (algebraMap A (PrimeASAlgebra p a) a) (primeASGenerator p a)
          (primeASGenerator_equation p a)) x y c
    _ = _ := congrArg (fun f : PrimeASAlgebra p a →ₐ[A] PrimeASAlgebra p a => x * f y)
      (primeASTorsorComponent_eq_deck p a c)

noncomputable def primeASCyclicTorsorEquiv (a : A) :
    PrimeASAlgebra p a ⊗[A] PrimeASAlgebra p a ≃ₐ[PrimeASAlgebra p a]
      (Multiplicative (ZMod p) → PrimeASAlgebra p a) :=
  (primeASTorsorEquiv p a).trans
    (AlgEquiv.piCongrLeft' (PrimeASAlgebra p a) (fun _ : ZMod p => PrimeASAlgebra p a)
      (Multiplicative.ofAdd : ZMod p ≃ Multiplicative (ZMod p)))

theorem primeASCyclicTorsorEquiv_tmul (a : A) (x y : PrimeASAlgebra p a)
    (c : Multiplicative (ZMod p)) :
    primeASCyclicTorsorEquiv p a (x ⊗ₜ[A] y) c = x * primeASDeckAction p a c y := by
  rw [primeASCyclicTorsorEquiv, AlgEquiv.trans_apply, AlgEquiv.piCongrLeft'_apply]
  exact primeASTorsorEquiv_tmul p a x y c.toAdd

end Ladic
