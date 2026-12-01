/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimeASAlgebra
public import Mathlib.RingTheory.Etale.StandardEtale

@[expose] public section

/-! The prime-characteristic Artin–Schreier algebra is étale. Its monic
presentation is identified with a standard étale presentation whose derivative
is minus one.
-/

namespace Ladic

open Polynomial

variable (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [Nontrivial A] [CharP A p]

noncomputable def primeASEtalePair (a : A) : StandardEtalePair A where
  f := primeASPolynomial p a
  monic_f := primeASPolynomial_monic p a
  g := 1
  cond := ⟨-1, 0, 0, by rw [primeASPolynomial_derivative]; simp⟩

noncomputable def primeASStandardEtaleEquiv (a : A) : (primeASEtalePair p a).Ring ≃ₐ[A] PrimeASAlgebra p a := by
  let P := primeASEtalePair p a
  have hx : P.HasMap (primeASGenerator p a) := by
    constructor
    · change (primeASPolynomial p a).eval₂ (algebraMap A (PrimeASAlgebra p a)) (primeASGenerator p a) = 0
      rw [primeASPolynomial_eval₂, primeASGenerator_equation, sub_self]
    · change IsUnit (aeval (primeASGenerator p a) (1 : A[X]))
      simp
  let f : P.Ring →ₐ[A] PrimeASAlgebra p a := P.lift (primeASGenerator p a) hx
  let g : PrimeASAlgebra p a →ₐ[A] P.Ring :=
    AdjoinRoot.liftAlgHom (primeASPolynomial p a) (Algebra.ofId A P.Ring) P.X P.hasMap_X.1
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AdjoinRoot.algHom_ext
    simp [f, g, primeASGenerator]
  · apply P.hom_ext
    simp [f, g, primeASGenerator]
    rfl

instance primeASAlgebra_etale (a : A) : Algebra.Etale A (PrimeASAlgebra p a) :=
  Algebra.Etale.of_equiv (primeASStandardEtaleEquiv p a)

end Ladic
