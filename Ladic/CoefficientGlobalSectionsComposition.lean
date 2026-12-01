/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientGlobalSections
public import Ladic.CoefficientOpenComposition

/-! The same direct-image global-sections comparison respects
composition. Both section maps go to the same terminal site object, so
their equality follows from terminal uniqueness. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  {X Y Z : Scheme.{u}}

theorem largeCoefficientPushforwardGlobalSectionsIso_comp
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) :
    (largeCoefficientGlobalSections L Z).map
        ((largeCoefficientPushforwardCompIso L f g).hom.app M) ≫
      (largeCoefficientPushforwardGlobalSectionsIso L (f ≫ g)).hom.app M =
    (largeCoefficientPushforwardGlobalSectionsIso L g).hom.app
        ((largeCoefficientPushforward L f).obj M) ≫
      (largeCoefficientPushforwardGlobalSectionsIso L f).hom.app M := by
  let U : Z.ProEt := ProEt.mk (𝟙 Z)
  let V := (proetaleBaseChange g).obj U
  let ef := (IsTerminal.isTerminalObj (proetaleBaseChange f) (ProEt.mk (𝟙 Y))
    (proetaleIdentityIsTerminal Y)).uniqueUpToIso (proetaleIdentityIsTerminal X)
  let eg := (IsTerminal.isTerminalObj (proetaleBaseChange g) U
    (proetaleIdentityIsTerminal Z)).uniqueUpToIso (proetaleIdentityIsTerminal Y)
  let efg := (IsTerminal.isTerminalObj (proetaleBaseChange (f ≫ g)) U
    (proetaleIdentityIsTerminal Z)).uniqueUpToIso (proetaleIdentityIsTerminal X)
  have hV : IsTerminal V :=
    IsTerminal.isTerminalObj (proetaleBaseChange g) U (proetaleIdentityIsTerminal Z)
  have hW := IsTerminal.isTerminalObj (proetaleBaseChange f) V hV
  have hsite : efg.inv ≫ (proetaleBaseChangeCompIso f g).hom.app U =
      ef.inv ≫ (proetaleBaseChange f).map eg.inv := hW.hom_ext _ _
  ext x
  change M.val.presheaf.map efg.inv.op
      (M.val.presheaf.map ((proetaleBaseChangeCompIso f g).hom.app U).op x) =
    M.val.presheaf.map ef.inv.op
      (M.val.presheaf.map ((proetaleBaseChange f).map eg.inv).op x)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  exact congrArg (fun k => M.val.presheaf.map k.op x) hsite

theorem largeCoefficientPushforwardGlobalSectionsIso_morphismEq
    {f g : X ⟶ Y} (h : f = g)
    (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) :
    (largeCoefficientGlobalSections L Y).map
        ((eqToIso (congrArg (largeCoefficientPushforward L) h)).hom.app M) ≫
      (largeCoefficientPushforwardGlobalSectionsIso L g).hom.app M =
    (largeCoefficientPushforwardGlobalSectionsIso L f).hom.app M := by
  cases h
  simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
  rw [(largeCoefficientGlobalSections L Y).map_id]
  exact Category.id_comp _

end Ladic
