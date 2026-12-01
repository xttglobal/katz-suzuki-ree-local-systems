/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeModuleRepresentableSections
public import Ladic.ModuleSheafExact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-! Module sheaves form a Grothendieck abelian category and have enough
injectives. Exact filtered colimits are reflected through the exact
faithful underlying-abelian-sheaf functor. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : TopCat.{u}) (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

theorem nativeFreeRepresentableHomEquiv_comp (U : Opens X)
    {M N : SheafOfModules.{u} R}
    (g : (nativeFreeRepresentableFunctor X R).obj U ⟶ M) (f : M ⟶ N) :
    nativeFreeRepresentableHomEquiv X R U N (g ≫ f) =
      f.val.app (op U) (nativeFreeRepresentableHomEquiv X R U M g) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  have h := adj.homEquiv_naturality_right g f
  exact (congrArg PresheafOfModules.freeYonedaEquiv h).trans
    (PresheafOfModules.freeYonedaEquiv_comp _ _)

instance nativeModule_hasSeparator : HasSeparator (SheafOfModules.{u} R) := by
  let A := (nativeFreeRepresentableFunctor X R).obj
  have hs : ObjectProperty.IsSeparating (.ofObj A) := by
    intro M N f g h
    apply SheafOfModules.hom_ext
    ext U s
    obtain ⟨a, rfl⟩ := (nativeFreeRepresentableHomEquiv X R U.unop M).surjective s
    have he := congrArg (nativeFreeRepresentableHomEquiv X R U.unop N) (h _ ⟨U.unop⟩ a)
    simpa only [nativeFreeRepresentableHomEquiv_comp] using he
  exact ⟨∐ A, hs.isSeparator_coproduct⟩

instance nativeModule_ab5 : AB5 (SheafOfModules.{u} R) where
  ofShape J _ _ := HasExactColimitsOfShape.domain_of_functor J (SheafOfModules.toSheaf R)

instance nativeModule_isGrothendieckAbelian :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) where

theorem nativeModule_enoughInjectives : EnoughInjectives (SheafOfModules.{u} R) := inferInstance

end Ladic
