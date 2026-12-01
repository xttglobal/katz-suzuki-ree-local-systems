/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Flat.Tensor

@[expose] public section
open scoped TensorProduct
namespace Ladic

/-- The finitely generated ideal test lets flatness descend along an
injective linear map when those ideals are themselves flat. -/
theorem flat_of_injective_of_fg_ideals_flat (R M N : Type*)
    [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [Module.Flat R M] (hR : ∀ I : Ideal R, I.FG → Module.Flat R I)
    (f : N →ₗ[R] M) (hf : Function.Injective f) : Module.Flat R N := by
  apply Module.Flat.iff_rTensor_injective.mpr
  intro I hI
  haveI : Module.Flat R I := hR I hI
  have hc : (f.lTensor R).comp (I.subtype.rTensor N) =
      TensorProduct.map I.subtype f := by ext; rfl
  apply Function.Injective.of_comp (f := f.lTensor R)
  rw [← LinearMap.coe_comp, hc]
  exact TensorProduct.map_injective_of_flat_flat' I.subtype f Subtype.val_injective hf

/-- Every submodule of a flat module is flat under the finitely generated
ideal condition. This is the needed weak-dimension-at-most-one implication. -/
theorem flat_submodule_of_fg_ideals_flat (R M : Type*)
    [CommRing R] [AddCommGroup M] [Module R M] [Module.Flat R M]
    (hR : ∀ I : Ideal R, I.FG → Module.Flat R I) (N : Submodule R M) :
    Module.Flat R N :=
  flat_of_injective_of_fg_ideals_flat R M N hR N.subtype Subtype.val_injective

end Ladic
