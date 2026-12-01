/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleBaseChange

/-! Regular constants from a common base ring are preserved by geometric
pullback on the pro-etale sites. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme

theorem proetaleBaseChange_constantRingMap
    {K : Type u} [CommRing K] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (bX : X ⟶ Spec (.of K)) (bY : Y ⟶ Spec (.of K))
    (hf : f ≫ bY = bX) (U : Y.ProEt) :
    ((ΓSpecIso (.of K)).inv ≫ (U.hom ≫ bY).appTop) ≫
        (pullback.fst U.hom f).appTop =
      (ΓSpecIso (.of K)).inv ≫
        (((proetaleBaseChange f).obj U).hom ≫ bX).appTop := by
  have h : pullback.fst U.hom f ≫ (U.hom ≫ bY) =
      pullback.snd U.hom f ≫ bX :=
    (Category.assoc (pullback.fst U.hom f) U.hom bY).symm.trans
      ((congrArg (fun k => k ≫ bY) (pullback.condition (f := U.hom) (g := f))).trans
        ((Category.assoc (pullback.snd U.hom f) f bY).trans
          (congrArg (fun k => pullback.snd U.hom f ≫ k) hf)))
  calc
    _ = (ΓSpecIso (.of K)).inv ≫
        ((U.hom ≫ bY).appTop ≫ (pullback.fst U.hom f).appTop) :=
      Category.assoc _ _ _
    _ = (ΓSpecIso (.of K)).inv ≫
        (pullback.fst U.hom f ≫ (U.hom ≫ bY)).appTop :=
      congrArg (fun k => (ΓSpecIso (.of K)).inv ≫ k)
        (Scheme.Hom.comp_appTop (pullback.fst U.hom f) (U.hom ≫ bY)).symm
    _ = _ := congrArg (fun k => (ΓSpecIso (.of K)).inv ≫ k.appTop) h

theorem proetaleBaseChange_constantUnit
    {K : Type u} [CommRing K] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (bX : X ⟶ Spec (.of K)) (bY : Y ⟶ Spec (.of K))
    (hf : f ≫ bY = bX) (U : Y.ProEt) (a : Kˣ) :
    Units.map (pullback.fst U.hom f).appTop.hom.toMonoidHom
      (Units.map ((ΓSpecIso (.of K)).inv ≫ (U.hom ≫ bY).appTop).hom.toMonoidHom a) =
    Units.map ((ΓSpecIso (.of K)).inv ≫
      (((proetaleBaseChange f).obj U).hom ≫ bX).appTop).hom.toMonoidHom a := by
  apply Units.ext
  exact ConcreteCategory.congr_hom (proetaleBaseChange_constantRingMap f bX bY hf U) (a : K)

end Ladic
