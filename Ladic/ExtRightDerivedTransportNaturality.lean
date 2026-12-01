/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ExtInjectiveResolutionNaturality
import Ladic.RightDerivedExactPostcomp

/-! Naturality of the Ext comparison after an additive functor
isomorphism, proved with the source abelian category abstract. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Abelian Opposite
universe w v u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  [HasInjectiveResolutions C]

theorem extRightDerivedTransportAddEquiv_naturality
    (X : C) (F : C ⥤ Ab.{v}) [F.Additive]
    (e : preadditiveCoyoneda.obj (op X) ≅ F)
    {Y Z : C} (g : Y ⟶ Z) (n : ℕ) (x : Ext.{w} X Y n) :
    ((extRightDerivedCoyonedaAddEquiv X Z n).trans
      (((rightDerivedNatIso _ e n).app Z).addCommGroupIsoToAddEquiv))
        (x.comp (Ext.mk₀ g) (add_zero n)) =
      (F.rightDerived n).map g
        (((extRightDerivedCoyonedaAddEquiv X Y n).trans
          (((rightDerivedNatIso _ e n).app Y).addCommGroupIsoToAddEquiv)) x) := by
  let η := rightDerivedNatIso _ e n
  change η.hom.app Z (extRightDerivedCoyonedaAddEquiv X Z n
      (x.comp (Ext.mk₀ g) (add_zero n))) =
    (F.rightDerived n).map g (η.hom.app Y (extRightDerivedCoyonedaAddEquiv X Y n x))
  rw [extRightDerivedCoyonedaAddEquiv_naturality]
  exact ConcreteCategory.congr_hom (η.hom.naturality g)
    (extRightDerivedCoyonedaAddEquiv X Y n x)

end Ladic
