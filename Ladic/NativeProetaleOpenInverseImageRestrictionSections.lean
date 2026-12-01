/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeProetaleOpenGmInverseImage
import Ladic.InverseImageTerminalDerivedSections

/-! The original inverse-image adjunction unit agrees, through the
restriction comparison, with restriction along the true counit. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

 theorem nativeProetaleInverseImageRestrictionUnit
    (F : Sheaf (ProEt.topology X) Ab.{u+1}) (V : X.ProEt) :
    ((proetaleAbInverseImageAdjunction j).unit.app F).hom.app (op V) ≫
      ((nativeProetaleRestrictionInverseImageIso j).hom.app F).hom.app
        (op ((proetaleBaseChange j).obj V)) =
    F.obj.map ((nativeProetaleComposeBaseChangeAdjunction j).counit.app V).op := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (proetaleAbInverseImageAdjunction j) (nativeProetaleRestrictionDirectImageAdjunction j) F
  change (proetaleAbInverseImageAdjunction j).unit.app F ≫
      ((proetaleBaseChange j).sheafPushforwardContinuous Ab.{u+1}
        (ProEt.topology X) (ProEt.topology Y)).map
        ((nativeProetaleRestrictionInverseImageIso j).hom.app F) =
    (nativeProetaleRestrictionDirectImageAdjunction j).unit.app F at h
  have hc := congrArg (fun q => q.hom.app (op V)) h
  exact hc.trans (nativeProetaleRestrictionUnit_component j F V)

def nativeOpenRestrictionBaseChangeTerminalSectionsMap :
    (sheafSections (ProEt.topology X) Ab.{u+1}).obj (op (ProEt.mk (𝟙 X))) ⟶
      nativeProetaleAbelianRestrictionFunctor (ProEt.mk j) ⋙
        (sheafSections (ProEt.topology Y) Ab.{u+1}).obj
          (op ((proetaleBaseChange j).obj (ProEt.mk (𝟙 X)))) where
  app F := F.obj.map
    ((nativeProetaleComposeBaseChangeAdjunction j).counit.app (ProEt.mk (𝟙 X))).op
  naturality {F G} a := (a.hom.naturality _).symm

 theorem nativeOpenInverseImageTerminalSections_restriction :
    inverseImageTerminalSectionsMap (proetaleBaseChange j)
        (proetaleAbInverseImageAdjunction j) ≫
      Functor.whiskerRight (nativeProetaleRestrictionInverseImageIso j).hom
        ((sheafSections (ProEt.topology Y) Ab.{u+1}).obj
          (op ((proetaleBaseChange j).obj (ProEt.mk (𝟙 X))))) =
    nativeOpenRestrictionBaseChangeTerminalSectionsMap j := by
  apply NatTrans.ext
  funext F
  exact nativeProetaleInverseImageRestrictionUnit j F (ProEt.mk (𝟙 X))

end Ladic
