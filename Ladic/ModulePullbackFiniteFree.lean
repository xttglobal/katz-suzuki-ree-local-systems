/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IntegralSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u₁ v₁ u₂ v₂ u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  [F.IsContinuous J K] {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]

/-- Module inverse image is additive, by preservation of finite coproducts. -/
instance modulePullback_additive : (SheafOfModules.pullback.{u} φ).Additive := by
  haveI : HasBinaryBiproducts (SheafOfModules.{u} S) :=
    HasBinaryBiproducts.of_hasBinaryProducts
  haveI : PreservesBinaryBiproducts (SheafOfModules.pullback.{u} φ) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- Inverse image preserves the product-based finite free module and its
specified rank, including rank zero. -/
noncomputable def modulePullbackFiniteFreeIso [F.Final] (r : ℕ) :
    (SheafOfModules.pullback.{u} φ).obj (finiteFree S r) ≅ finiteFree R r :=
  PreservesProduct.iso (SheafOfModules.pullback.{u} φ)
    (fun _ : Fin r => SheafOfModules.unit S) ≪≫
      Pi.mapIso (fun _ => asIso (SheafOfModules.pullbackObjUnitToUnit φ))

end Ladic
