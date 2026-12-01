/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientOpenPushforwardFullyFaithful
public import Ladic.CoefficientUnitAdjunctionComposition
public import Ladic.AdjunctionInsideOpenUnit

/-! A closed target lying inside an open chart restricts to its chart
target. The target comparison preserves the adjunction unit, which is
needed to glue the original boundary map. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  {Z U X : Scheme.{u}} (i : Z ⟶ U) (j : U ⟶ X) [IsOpenImmersion j]

def largeCoefficientClosedTargetInOpenIso
    (M : SheafOfModules.{u+1} (largeCoefficientRing X K)) :
    (largeCoefficientPullback K j).obj
        ((largeCoefficientPushforward K (i ≫ j)).obj
          ((largeCoefficientPullback K (i ≫ j)).obj M)) ≅
      (largeCoefficientPushforward K i).obj
        ((largeCoefficientPullback K i).obj ((largeCoefficientPullback K j).obj M)) := by
  let N := (largeCoefficientPushforward K i).obj
    ((largeCoefficientPullback K i).obj ((largeCoefficientPullback K j).obj M))
  haveI : IsIso ((largeCoefficientPullbackAdjunction K j).counit.app N) :=
    largeCoefficientOpenPushforward_counit_isIso K j N
  exact (largeCoefficientPullback K j).mapIso
      ((largeCoefficientPushforward K (i ≫ j)).mapIso
        ((largeCoefficientPullbackCompIso K i j).app M).symm) ≪≫
    (largeCoefficientPullback K j).mapIso
      ((largeCoefficientPushforwardCompIso K i j).symm.app
        ((largeCoefficientPullback K i).obj ((largeCoefficientPullback K j).obj M))) ≪≫
    asIso ((largeCoefficientPullbackAdjunction K j).counit.app N)

theorem largeCoefficientClosedTargetInOpenIso_unit
    (M : SheafOfModules.{u+1} (largeCoefficientRing X K)) :
    (largeCoefficientPullback K j).map
        ((largeCoefficientPullbackAdjunction K (i ≫ j)).unit.app M) ≫
      (largeCoefficientClosedTargetInOpenIso K i j M).hom =
      (largeCoefficientPullbackAdjunction K i).unit.app
        ((largeCoefficientPullback K j).obj M) := by
  let F := largeCoefficientPullback K j
  let R := largeCoefficientPushforward K j
  let N := (largeCoefficientPushforward K i).obj
    ((largeCoefficientPullback K i).obj (F.obj M))
  let t : F.obj M ⟶ N := (largeCoefficientPullbackAdjunction K i).unit.app (F.obj M)
  let u : M ⟶ R.obj (F.obj M) := (largeCoefficientPullbackAdjunction K j).unit.app M
  let v : R.obj N ⟶ (largeCoefficientPushforward K (i ≫ j)).obj
      ((largeCoefficientPullback K i).obj (F.obj M)) :=
    (largeCoefficientPushforwardCompIso K i j).hom.app
      ((largeCoefficientPullback K i).obj (F.obj M))
  let w : (largeCoefficientPushforward K (i ≫ j)).obj
      ((largeCoefficientPullback K i).obj (F.obj M)) ⟶
      (largeCoefficientPushforward K (i ≫ j)).obj
        ((largeCoefficientPullback K (i ≫ j)).obj M) :=
    (largeCoefficientPushforward K (i ≫ j)).map
      ((largeCoefficientPullbackCompIso K i j).hom.app M)
  haveI : IsIso ((largeCoefficientPullbackAdjunction K j).counit.app N) :=
    largeCoefficientOpenPushforward_counit_isIso K j N
  have ht : F.map (u ≫ R.map t) ≫
      (largeCoefficientPullbackAdjunction K j).counit.app N = t :=
    adjunctionInsideOpen_unit (largeCoefficientPullbackAdjunction K j)
      (largeCoefficientPullbackAdjunction K i) M
  have hti : F.map (u ≫ R.map t) =
      t ≫ inv ((largeCoefficientPullbackAdjunction K j).counit.app N) :=
    (IsIso.eq_comp_inv ((largeCoefficientPullbackAdjunction K j).counit.app N)).mpr ht
  have hu : u ≫ R.map t ≫ v ≫ w =
      (largeCoefficientPullbackAdjunction K (i ≫ j)).unit.app M :=
    largeCoefficientPullbackAdjunction_unit_comp K i j M
  apply (cancel_mono (largeCoefficientClosedTargetInOpenIso K i j M).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  calc
    _ = F.map (u ≫ R.map t ≫ v ≫ w) := congrArg F.map hu.symm
    _ = F.map (u ≫ R.map t) ≫ F.map (v ≫ w) :=
      (congrArg F.map (Category.assoc u (R.map t) (v ≫ w)).symm).trans
        (F.map_comp (u ≫ R.map t) (v ≫ w))
    _ = F.map (u ≫ R.map t) ≫ F.map v ≫ F.map w :=
      congrArg (fun q => F.map (u ≫ R.map t) ≫ q) (F.map_comp v w)
    _ = (t ≫ inv ((largeCoefficientPullbackAdjunction K j).counit.app N)) ≫
        F.map ((largeCoefficientPushforwardCompIso K i j).hom.app
          ((largeCoefficientPullback K i).obj (F.obj M))) ≫
        F.map ((largeCoefficientPushforward K (i ≫ j)).map
          ((largeCoefficientPullbackCompIso K i j).hom.app M)) := by
      rw [hti]
    _ = _ := by
      simp only [largeCoefficientClosedTargetInOpenIso, Iso.trans_inv,
        Functor.mapIso_inv, Iso.symm_inv, Iso.app_inv, Iso.app_hom,
        asIso_inv, Category.assoc]
      rfl

end Ladic
