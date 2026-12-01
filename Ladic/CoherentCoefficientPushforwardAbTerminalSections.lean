/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientPushforwardUnderlyingSheaf
public import Ladic.ContinuousSheafIntegerDirectImage
public import Ladic.CoherentProetaleAbSchemeIsoPushforward

/-! The ordinary global-section comparison for original continuous
coefficient modules has the same underlying abelian map as sheaf direct
image and the same terminal-object comparison. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  {X Y : Scheme.{u}} (f : X ⟶ Y)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def proetaleAbPushforwardGlobalSectionsIso :
    proetaleAbPushforward f ⋙
        (sheafSections (ProEt.topology Y) Ab.{u+1}).obj (op (ProEt.mk (𝟙 Y))) ≅
      (sheafSections (ProEt.topology X) Ab.{u+1}).obj (op (ProEt.mk (𝟙 X))) :=
  continuousPushforwardTerminalSectionsIso
    (J := ProEt.topology Y) (K := ProEt.topology X) (proetaleBaseChange f)
    (IsTerminal.isTerminalObj (proetaleBaseChange f) (ProEt.mk (𝟙 Y))
      (proetaleIdentityIsTerminal Y)) (proetaleIdentityIsTerminal X)

theorem largeCoefficientPushforwardGlobalSections_underlying
    (M : SheafOfModules.{u+1} (largeCoefficientRing X L))
    (x : (largeCoefficientGlobalSections L Y).obj
      ((largeCoefficientPushforward L f).obj M)) :
    (largeCoefficientPushforwardGlobalSectionsIso L f).hom.app M x =
      (proetaleAbPushforwardGlobalSectionsIso f).hom.app
        ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M) x := by
  let e := (IsTerminal.isTerminalObj (proetaleBaseChange f) (ProEt.mk (𝟙 Y))
    (proetaleIdentityIsTerminal Y)).uniqueUpToIso (proetaleIdentityIsTerminal X)
  change M.val.presheaf.map e.inv.op x = M.val.presheaf.map e.inv.op x
  rfl

end Ladic
