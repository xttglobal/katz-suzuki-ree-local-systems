/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientGlobalSectionsComposition
public import Ladic.FunctorIsoSectionsCancellation

/-! The same canonical direct-image fixed-source transport, on every
source module, has the identity ordinary-global-sections action. The
scheme equality and native terminal-section coherence prove the square. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  {X Z : Scheme.{u}} (i : Z ⟶ X) (a : X ⟶ X) (h : i ≫ a = i)

def fixedBoundaryCoefficientFunctorTransportIso :
    largeCoefficientPushforward L i ⋙ largeCoefficientPushforward L a ≅
      largeCoefficientPushforward L i :=
  largeCoefficientPushforwardCompIso L i a ≪≫
    eqToIso (congrArg (largeCoefficientPushforward L) h)

theorem fixedBoundaryCoefficientFunctorTransportIso_sections
    (M : SheafOfModules.{u+1} (largeCoefficientRing Z L)) :
    (largeCoefficientGlobalSections L X).map
        ((fixedBoundaryCoefficientFunctorTransportIso L i a h).hom.app M) ≫
      (largeCoefficientPushforwardGlobalSectionsIso L i).hom.app M =
    (largeCoefficientPushforwardGlobalSectionsIso L a).hom.app
        ((largeCoefficientPushforward L i).obj M) ≫
      (largeCoefficientPushforwardGlobalSectionsIso L i).hom.app M := by
  dsimp only [fixedBoundaryCoefficientFunctorTransportIso, Iso.trans_hom, NatTrans.comp_app]
  rw [Functor.map_comp, Category.assoc,
    largeCoefficientPushforwardGlobalSectionsIso_morphismEq L h M]
  exact largeCoefficientPushforwardGlobalSectionsIso_comp L i a M

theorem fixedBoundaryCoefficientFunctorTransportIso_inv_sections_action_app
    (M : SheafOfModules.{u+1} (largeCoefficientRing Z L)) :
    (largeCoefficientGlobalSections L X).map
        ((fixedBoundaryCoefficientFunctorTransportIso L i a h).inv.app M) ≫
      (largeCoefficientPushforwardGlobalSectionsIso L a).hom.app
        ((largeCoefficientPushforward L i).obj M) =
      𝟙 ((largeCoefficientGlobalSections L X :
        SheafOfModules.{u+1} (largeCoefficientRing X L) ⥤ ModuleCat.{u+1,u} L).obj
          ((largeCoefficientPushforward L i).obj M)) := by
  let ΓX : SheafOfModules.{u+1} (largeCoefficientRing X L) ⥤ ModuleCat.{u+1,u} L :=
    largeCoefficientGlobalSections.{u} L X
  let ΓZ : SheafOfModules.{u+1} (largeCoefficientRing Z L) ⥤ ModuleCat.{u+1,u} L :=
    largeCoefficientGlobalSections.{u} L Z
  let Q : SheafOfModules.{u+1} (largeCoefficientRing Z L) ⥤
      SheafOfModules.{u+1} (largeCoefficientRing X L) := largeCoefficientPushforward.{u} L i
  let P : SheafOfModules.{u+1} (largeCoefficientRing X L) ⥤
      SheafOfModules.{u+1} (largeCoefficientRing X L) := largeCoefficientPushforward.{u} L a
  let e : P.obj (Q.obj M) ≅ Q.obj M :=
    (fixedBoundaryCoefficientFunctorTransportIso.{u} L i a h).app M
  let k : ΓX.obj (Q.obj M) ≅ ΓZ.obj M :=
    (largeCoefficientPushforwardGlobalSectionsIso.{u} L i).app M
  let t : ΓX.obj (P.obj (Q.obj M)) ⟶ ΓX.obj (Q.obj M) :=
    (largeCoefficientPushforwardGlobalSectionsIso.{u} L a).hom.app (Q.obj M)
  exact functorIsoSectionsCancellation ΓX e k t
    (fixedBoundaryCoefficientFunctorTransportIso_sections.{u} L i a h M)

theorem fixedBoundaryCoefficientFunctorTransportIso_inv_sections_action :
    Functor.whiskerRight (fixedBoundaryCoefficientFunctorTransportIso L i a h).inv
        (largeCoefficientGlobalSections L X :
          SheafOfModules.{u+1} (largeCoefficientRing X L) ⥤ ModuleCat.{u+1,u} L) ≫
      Functor.whiskerLeft (largeCoefficientPushforward L i)
        (largeCoefficientPushforwardGlobalSectionsIso L a).hom =
      𝟙 (largeCoefficientPushforward L i ⋙
        (largeCoefficientGlobalSections L X :
          SheafOfModules.{u+1} (largeCoefficientRing X L) ⥤ ModuleCat.{u+1,u} L)) := by
  apply NatTrans.ext
  funext M
  exact fixedBoundaryCoefficientFunctorTransportIso_inv_sections_action_app L i a h M

end Ladic
