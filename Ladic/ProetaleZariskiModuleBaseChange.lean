/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleOpenBaseChange
public import Ladic.ProetaleModuleBaseChange
public import Ladic.GmTorsorZariskiModuleCoefficients
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Base change on the pro-etale module sheaves restricts to Zariski
module pushforward. The map uses the canonical geometric open pullback
comparison and the structural ring morphism. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem proetaleOpenBaseChange_coefficient (U : Y.Opens) (r : Γ(Y, U)) :
    (largeProetaleStructureRing X).obj.map (proetaleOpenBaseChangeObjIso f U).hom.op
      ((proetaleModuleRingMap f).hom.app (op (ProEt.mk U.ι))
        ((proetaleZariskiNativeCoefficientMap Y).app (op U) r)) =
      (proetaleZariskiNativeCoefficientMap X).app (op (f ⁻¹ᵁ U)) (f.app U r) := by
  apply ULift.ext
  exact proetaleOpenBaseChangeObjIso_appTop f U r

variable
  (M : SheafOfModules.{u+1} (frameCoefficientRing (largeProetaleStructureRing Y)))
  (N : SheafOfModules.{u+1} (frameCoefficientRing (largeProetaleStructureRing X)))
  (b : M ⟶ (SheafOfModules.pushforward (proetaleModuleRingMap f)).obj N)

/-- Restrict the base-changed section to the inverse-image open. -/
def proetaleZariskiBaseChangeSection (U : Y.Opens) :
    M.val.obj (op (ProEt.mk U.ι)) →+ N.val.obj (op (ProEt.mk (f ⁻¹ᵁ U).ι)) :=
  ((N.val.map (proetaleOpenBaseChangeObjIso f U).hom.op).hom.toAddMonoidHom).comp
    (b.val.app (op (ProEt.mk U.ι))).hom.toAddMonoidHom

theorem proetaleZariskiBaseChangeSection_smul (U : Y.Opens) (r : Γ(Y, U))
    (x : M.val.obj (op (ProEt.mk U.ι))) :
    proetaleZariskiBaseChangeSection f M N b U
        ((proetaleZariskiNativeCoefficientMap Y).app (op U) r • x) =
      (proetaleZariskiNativeCoefficientMap X).app (op (f ⁻¹ᵁ U)) (f.app U r) •
        proetaleZariskiBaseChangeSection f M N b U x := by
  let a : (frameCoefficientRing (largeProetaleStructureRing Y)).obj.obj
      (op (ProEt.mk U.ι)) := (proetaleZariskiNativeCoefficientMap Y).app (op U) r
  let W := (proetaleBaseChange f).op.obj (op (ProEt.mk U.ι))
  let y : N.val.obj W := b.val.app (op (ProEt.mk U.ι)) x
  let c : (frameCoefficientRing (largeProetaleStructureRing X)).obj.obj W :=
    (proetaleModuleRingMap f).hom.app (op (ProEt.mk U.ι)) a
  have hb : (b.val.app (op (ProEt.mk U.ι)) (a • x) : N.val.obj W) = c • y :=
    (b.val.app (op (ProEt.mk U.ι))).hom.map_smul a x
  exact (congrArg
      (fun z : N.val.obj ((proetaleBaseChange f).op.obj (op (ProEt.mk U.ι))) =>
        N.val.map (proetaleOpenBaseChangeObjIso f U).hom.op z) hb).trans
    ((N.val.map_smul (proetaleOpenBaseChangeObjIso f U).hom.op
      c y).trans
      (congrArg (fun c : (largeProetaleStructureRing X).obj.obj
          (op (ProEt.mk (f ⁻¹ᵁ U).ι)) =>
        c • proetaleZariskiBaseChangeSection f M N b U x)
        (proetaleOpenBaseChange_coefficient f U r)))

theorem proetaleZariskiBaseChangeSection_naturality {U V : Y.Opens} (i : U ⟶ V)
    (x : M.val.obj (op (ProEt.mk V.ι))) :
    proetaleZariskiBaseChangeSection f M N b U
        (M.val.map ((opensToProetale Y).map i).op x) =
      N.val.map ((opensToProetale X).map ((Opens.map f.base).map i)).op
        (proetaleZariskiBaseChangeSection f M N b V x) := by
  let g : ProEt.mk U.ι ⟶ ProEt.mk V.ι := (opensToProetale Y).map i
  let j : ProEt.mk (f ⁻¹ᵁ U).ι ⟶ ProEt.mk (f ⁻¹ᵁ V).ι :=
    (opensToProetale X).map ((Opens.map f.base).map i)
  let eU := (proetaleOpenBaseChangeObjIso f U).hom
  let eV := (proetaleOpenBaseChangeObjIso f V).hom
  let y : N.val.obj ((proetaleBaseChange f).op.obj (op (ProEt.mk V.ι))) :=
    b.val.app (op (ProEt.mk V.ι)) x
  have hb : (b.val.app (op (ProEt.mk U.ι)) (M.val.map g.op x) :
      N.val.obj ((proetaleBaseChange f).op.obj (op (ProEt.mk U.ι)))) =
      N.val.map ((proetaleBaseChange f).map g).op y :=
    PresheafOfModules.naturality_apply b.val g.op x
  have hn : j ≫ eV = eU ≫ (proetaleBaseChange f).map g :=
    (proetaleOpenBaseChangeIso f).hom.naturality i
  have ho : ((proetaleBaseChange f).map g).op ≫ eU.op = eV.op ≫ j.op :=
    congrArg Quiver.Hom.op hn.symm
  exact (congrArg (fun z : N.val.obj
      ((proetaleBaseChange f).op.obj (op (ProEt.mk U.ι))) => N.val.map eU.op z) hb).trans
    ((N.val.map_comp_apply ((proetaleBaseChange f).map g).op eU.op y).symm.trans
      ((N.val.congr_map_apply ho y).trans (N.val.map_comp_apply eV.op j.op y)))

/-- Pro-etale semilinear maps induce Zariski maps. The coefficient
universe changes, but sections and their restrictions are the displayed
geometric ones. -/
def proetaleZariskiNativeModuleBaseChangeMap :
    (proetaleZariskiNativeModuleRestriction Y).obj M ⟶
      (SheafOfModules.pushforward.{u+1} f.toRingCatSheafHom).obj
        ((proetaleZariskiNativeModuleRestriction X).obj N) where
  val :=
    { app U := ModuleCat.ofHom
        (X := ((proetaleZariskiNativeModuleRestriction Y).obj M).val.obj U)
        (Y := ((SheafOfModules.pushforward.{u+1} f.toRingCatSheafHom).obj
          ((proetaleZariskiNativeModuleRestriction X).obj N)).val.obj U)
        { toFun := proetaleZariskiBaseChangeSection f M N b U.unop
          map_add' := (proetaleZariskiBaseChangeSection f M N b U.unop).map_add
          map_smul' := proetaleZariskiBaseChangeSection_smul f M N b U.unop }
      naturality {U V} i := by
        ext x
        exact proetaleZariskiBaseChangeSection_naturality f M N b i.unop x }

end Ladic
