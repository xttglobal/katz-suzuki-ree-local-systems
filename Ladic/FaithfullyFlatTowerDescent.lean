/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section
namespace Ladic
open TensorProduct
set_option backward.isDefEq.respectTransparency false

/-- Flatness of a composite descends through a faithfully flat final map.
This is the module argument used in Stacks, Tag 092K. -/
theorem flat_of_faithfullyFlat_tower (R S T : Type*)
    [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Module.Flat R T] [Module.FaithfullyFlat S T] : Module.Flat R S := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro M N _ _ _ _ f hf
  let fS := AlgebraTensorModule.lTensor S S f
  let fT := AlgebraTensorModule.lTensor S T f
  let eM := AlgebraTensorModule.cancelBaseChange R S S T M
  let eN := AlgebraTensorModule.cancelBaseChange R S S T N
  have hnat : fT.comp eM.toLinearMap = eN.toLinearMap.comp (fS.lTensor T) :=
    AlgebraTensorModule.lTensor_comp_cancelBaseChange R S S f
  have hi : Function.Injective fT :=
    Module.Flat.lTensor_preserves_injective_linearMap f hf
  have hbase : Function.Injective (fS.lTensor T) := by
    intro x y hxy
    apply eM.injective
    apply hi
    exact (LinearMap.congr_fun hnat x).trans
      ((congrArg eN hxy).trans (LinearMap.congr_fun hnat y).symm)
  exact (Module.FaithfullyFlat.lTensor_injective_iff_injective S T fS).mp hbase

end Ladic
