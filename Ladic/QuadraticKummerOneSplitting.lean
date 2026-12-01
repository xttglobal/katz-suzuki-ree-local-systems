/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.QuadraticKummerOneField
public import Ladic.QuadraticKummerBaseChange
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.RingTheory.TensorProduct.Pi

@[expose] public section

/-! # The unit-parameter quadratic algebra splits in characteristic three
Transport the prime-field splitting through tensor base change.
-/

namespace Ladic

open scoped TensorProduct

variable (A : Type*) [CommRing A] [Nontrivial A] [CharP A 3]

variable [Algebra (ZMod 3) A]

noncomputable def quadraticKummerOneBaseChange :
    A ⊗[ZMod 3] QuadraticKummerAlgebra (1 : ZMod 3) ≃ₐ[A] QuadraticKummerAlgebra (1 : A) := by
  exact (algebraMap (ZMod 3) A).map_one ▸ (quadraticKummerBaseChangeEquiv (B := A) (1 : ZMod 3))

omit [Nontrivial A] [CharP A 3] in
theorem quadraticKummerOneBaseChange_generator :
    quadraticKummerOneBaseChange A (1 ⊗ₜ[ZMod 3] quadraticKummerGenerator (1 : ZMod 3)) =
      quadraticKummerGenerator (1 : A) := by
  have general (a : A) (ha : algebraMap (ZMod 3) A 1 = a) :
      (show A ⊗[ZMod 3] QuadraticKummerAlgebra (1 : ZMod 3) ≃ₐ[A] QuadraticKummerAlgebra a from
        ha ▸ quadraticKummerBaseChangeEquiv (B := A) (1 : ZMod 3))
          (1 ⊗ₜ[ZMod 3] quadraticKummerGenerator (1 : ZMod 3)) = quadraticKummerGenerator a := by
    subst a
    exact quadraticKummerTensorForward_generator (B := A) (1 : ZMod 3)
  exact general 1 (algebraMap (ZMod 3) A).map_one

noncomputable def quadraticKummerOneEquiv : QuadraticKummerAlgebra (1 : A) ≃ₐ[A] (ℤˣ → A) :=
  (quadraticKummerOneBaseChange A).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) (quadraticKummerOneFieldEquiv)).trans
      (Algebra.TensorProduct.piScalarRight (ZMod 3) A A (ℤˣ)))

omit [Nontrivial A] [CharP A 3] in
theorem quadraticKummerOneEquiv_generator (c : ℤˣ) :
    quadraticKummerOneEquiv A (quadraticKummerGenerator (1 : A)) c = ((c : ℤ) : A) := by
  rw [← quadraticKummerOneBaseChange_generator A]
  simp only [quadraticKummerOneEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    map_one, Algebra.TensorProduct.piScalarRight_tmul,
    Algebra.smul_def, mul_one]
  change algebraMap (ZMod 3) A (quadraticKummerOneFieldEquiv (quadraticKummerGenerator 1) c) = _
  rw [quadraticKummerOneFieldEquiv_generator]
  exact map_intCast (algebraMap (ZMod 3) A) (c : ℤ)

end Ladic
