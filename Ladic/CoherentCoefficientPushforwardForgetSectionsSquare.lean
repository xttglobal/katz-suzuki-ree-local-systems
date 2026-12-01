/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoherentCoefficientPushforwardAbTerminalSections
public import Ladic.CoefficientGlobalCohomologyForget

/-! The ordinary coefficient-forget square for the same original module
direct image, underlying sheaf direct image, and native terminal maps. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  {X Y : Scheme.{u}} (f : X ⟶ Y)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem coefficientPushforwardForgetSections_square :
    Functor.whiskerRight (largeCoefficientPushforwardGlobalSectionsIso L f).hom
        (forget₂ (ModuleCat.{u+1} L) Ab.{u+1}) ≫
      (largeCoefficientGlobalSectionsForgetIso L X).hom =
    Functor.whiskerLeft (largeCoefficientPushforward L f)
        (largeCoefficientGlobalSectionsForgetIso L Y).hom ≫
      Functor.whiskerRight (largeCoefficientPushforwardUnderlyingIso L f).hom
        ((sheafSections (ProEt.topology Y) Ab.{u+1}).obj
          (op (ProEt.mk (𝟙 Y)))) ≫
      Functor.whiskerLeft (SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L))
        (proetaleAbPushforwardGlobalSectionsIso f).hom := by
  apply NatTrans.ext
  funext M
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change (largeCoefficientPushforwardGlobalSectionsIso L f).hom.app M x =
    (proetaleAbPushforwardGlobalSectionsIso f).hom.app
      ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M) x
  exact largeCoefficientPushforwardGlobalSections_underlying L f M x

end Ladic
