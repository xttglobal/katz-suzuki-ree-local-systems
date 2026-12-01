/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimeASZeroField
public import Ladic.PrimeASBaseChange
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.RingTheory.TensorProduct.Pi

@[expose] public section

/-! # Splitting the zero Artin–Schreier algebra over the base ring

Extend the proved prime-field splitting by the tensor base-change
isomorphism. Tensor product commutes with the finite product of fields.
-/

namespace Ladic

open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Nontrivial A] [CharP A p]

variable [Algebra (ZMod p) A]

noncomputable def primeASZeroBaseChange :
    A ⊗[ZMod p] PrimeASAlgebra p (0 : ZMod p) ≃ₐ[A] PrimeASAlgebra p (0 : A) := by
  exact (algebraMap (ZMod p) A).map_zero ▸ (primeASBaseChangeEquiv p (B := A) (0 : ZMod p))

omit [Nontrivial A] [CharP A p] in
theorem primeASZeroBaseChange_generator :
    primeASZeroBaseChange p A (1 ⊗ₜ[ZMod p] primeASGenerator p (0 : ZMod p)) =
      primeASGenerator p (0 : A) := by
  have general (a : A) (ha : algebraMap (ZMod p) A 0 = a) :
      (show A ⊗[ZMod p] PrimeASAlgebra p (0 : ZMod p) ≃ₐ[A] PrimeASAlgebra p a from
        ha ▸ primeASBaseChangeEquiv p (B := A) (0 : ZMod p))
          (1 ⊗ₜ[ZMod p] primeASGenerator p (0 : ZMod p)) = primeASGenerator p a := by
    subst a
    exact primeASTensorForward_generator p (B := A) (0 : ZMod p)
  exact general 0 (algebraMap (ZMod p) A).map_zero

noncomputable def primeASZeroEquiv : PrimeASAlgebra p (0 : A) ≃ₐ[A] (ZMod p → A) :=
  (primeASZeroBaseChange p A).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) (primeASZeroFieldEquiv p)).trans
      (Algebra.TensorProduct.piScalarRight (ZMod p) A A (ZMod p)))

omit [Nontrivial A] in
theorem primeASZeroEquiv_generator (c : ZMod p) :
    primeASZeroEquiv p A (primeASGenerator p (0 : A)) c = primeASConstant p c := by
  rw [← primeASZeroBaseChange_generator p A]
  simp only [primeASZeroEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    map_one, Algebra.TensorProduct.piScalarRight_tmul,
    Algebra.smul_def, mul_one]
  change algebraMap (ZMod p) A (primeASZeroFieldEquiv p (primeASGenerator p 0) c) = _
  rw [primeASZeroFieldEquiv_generator]
  exact RingHom.congr_fun (Subsingleton.elim (algebraMap (ZMod p) A) (primeASConstant p)) c

end Ladic
