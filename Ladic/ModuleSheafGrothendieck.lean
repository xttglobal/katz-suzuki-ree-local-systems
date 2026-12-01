/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleSheafGenerator
public import Ladic.ModuleSheafExact
public import Ladic.CoefficientPullback
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

@[expose] public section

/-! Grothendieck module-sheaf categories and injective resolutions. -/
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w a b
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{w}) [HasSheafify J Ab.{w}]
  [J.WEqualsLocallyBijective Ab.{w}]

instance moduleSheaf_hasExactFilteredColimits (I : Type a) [Category.{b} I] [IsFiltered I]
    [HasColimitsOfShape I Ab.{w}] [HasExactColimitsOfShape I Ab.{w}] :
    HasExactColimitsOfShape I (SheafOfModules.{w} R) :=
  HasExactColimitsOfShape.domain_of_functor I (SheafOfModules.toSheaf R)

instance moduleSheaf_hasFilteredColimits [HasFilteredColimitsOfSize.{a,b} Ab.{w}] :
    HasFilteredColimitsOfSize.{a,b} (SheafOfModules.{w} R) where
  HasColimitsOfShape _ := by infer_instance

instance moduleSheaf_ab5 [HasFilteredColimitsOfSize.{a,b} Ab.{w}] [AB5OfSize.{a,b} Ab.{w}] :
    AB5OfSize.{a,b} (SheafOfModules.{w} R) where
  ofShape _ _ _ := inferInstance

theorem moduleSheaf_isGrothendieckAbelian
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{max u v w})
    [HasSheafify J Ab.{max u v w}] [J.WEqualsLocallyBijective Ab.{max u v w}] :
    IsGrothendieckAbelian.{max u v w} (SheafOfModules.{max u v w} R) := by
  letI := moduleSheaf_hasSeparator R
  exact { hasFilteredColimitsOfSize := ⟨fun _ _ _ => inferInstance⟩ }

variable (X : Scheme.{u}) (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]

instance largeCoefficientModule_isGrothendieckAbelian :
    IsGrothendieckAbelian.{u+1} (SheafOfModules.{u+1} (largeCoefficientRing X K)) :=
  moduleSheaf_isGrothendieckAbelian.{u+1,u,0} (largeCoefficientRing X K)

instance largeCoefficientModule_enoughInjectives :
    EnoughInjectives (SheafOfModules.{u+1} (largeCoefficientRing X K)) := inferInstance

instance largeCoefficientModule_hasInjectiveResolutions :
    HasInjectiveResolutions (SheafOfModules.{u+1} (largeCoefficientRing X K)) := inferInstance
end Ladic
