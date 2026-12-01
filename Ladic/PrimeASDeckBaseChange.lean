/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimeASTorsorAlgebra

@[expose] public section

/-! Tensor base change respects the prime-field deck translations. -/
namespace Ladic
variable (p : ℕ) [Fact p.Prime] {A B : Type*} [CommRing A] [Nontrivial A] [CharP A p]
  [CommRing B] [Nontrivial B] [CharP B p] [Algebra A B]

theorem primeASBaseChangeHom_deck (f : A) (c : ZMod p) :
    (primeASBaseChangeHom p (B := B) f).comp (primeASDeck p f c) =
      ((primeASDeck p (algebraMap A B f) c).restrictScalars A).comp
        (primeASBaseChangeHom p (B := B) f) := by
  apply primeASAlgebra_hom_ext
  change primeASBaseChangeHom p f (primeASDeck p f c (primeASGenerator p f)) =
    primeASDeck p (algebraMap A B f) c (primeASBaseChangeHom p f (primeASGenerator p f))
  rw [primeASDeck_generator, map_add, primeASBaseChangeHom_generator, AlgHom.commutes,
    primeASDeck_generator, IsScalarTower.algebraMap_apply A B (PrimeASAlgebra p (algebraMap A B f)),
    primeASConstant_natural]

end Ladic
