/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ScalarExtensionLineTrivialization
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! A map of descended lines is an isomorphism if its coordinates agree
after a faithfully flat cover. The new base algebra need not be flat. -/

@[expose] public noncomputable section
open TensorProduct
namespace Ladic

variable (R S A B M N : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B]
  [Algebra S B] [Algebra A B] [IsScalarTower R S B] [IsScalarTower R A B]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module A N]
  [Module.FaithfullyFlat A B]

/-- Canonical coordinates on a faithfully flat cover detect an isomorphism
after arbitrary base change of the original line. -/
theorem faithfullyFlatLineMap_bijective
    (e : S ⊗[R] M ≃ₗ[S] S) (e' : B ⊗[A] N ≃ₗ[B] B)
    (f : A ⊗[R] M →ₗ[A] N)
    (h : ∀ m, e' ((1 : B) ⊗ₜ[A] f ((1 : A) ⊗ₜ[R] m)) =
      algebraMap S B (e ((1 : S) ⊗ₜ[R] m))) : Function.Bijective f := by
  let c := AlgebraTensorModule.cancelBaseChange R A B B M
  let k : B ⊗[R] M →ₗ[B] B :=
    e'.toLinearMap.comp ((f.baseChange B).comp c.symm.toLinearMap)
  have hk : Function.Bijective k :=
    scalarExtensionLineMap_bijective R S B M e k h
  have hb : Function.Bijective (f.baseChange B) := by
    constructor
    · intro x y hxy
      apply c.injective
      apply hk.1
      change e' (f.baseChange B (c.symm (c x))) =
        e' (f.baseChange B (c.symm (c y)))
      simpa only [c.symm_apply_apply] using congrArg e' hxy
    · intro y
      obtain ⟨x, hx⟩ := hk.2 (e' y)
      refine ⟨c.symm x, e'.injective hx⟩
  exact (Module.FaithfullyFlat.lTensor_bijective_iff_bijective A B f).mp hb

end Ladic
