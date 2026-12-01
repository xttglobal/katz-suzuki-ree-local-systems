/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteCompactSections
import Ladic.CoefficientOpenNativeUnitRestriction

/-! Restricting global coefficient sections commutes with direct image
in each Cartesian square of opens. Both composites come from the
unique arrow into the base change of the terminal pro-étale object. -/
noncomputable section
universe v
namespace Katz.FiniteCompact
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
variable (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
variable {X Y V W : Scheme}
local notation "objId" => fun X : Scheme => ProEt.mk (𝟙 X)
local notation "S" => largeCoefficientGlobalSections E
local notation "R" => largeCoefficientOpenRestriction E
local notation "df" => largeCoefficientPushforward E

def sectionArrow (j : X ⟶ Y) [IsOpenImmersion j] :
    (proetaleCompose j).obj (objId X) ⟶ objId Y :=
  (proetaleIdentityIsTerminal Y).from _

def openSectionPullback (j : X ⟶ Y) [IsOpenImmersion j] :
    S Y ⟶ R j ⋙ S X where
  app M := ModuleCat.ofHom (X := (S Y).obj M) (Y := (S X).obj ((R j).obj M))
    { toFun := M.val.map (sectionArrow j).op
      map_add' := map_add _
      map_smul' c s := by
        change M.val.map (sectionArrow j).op ((largeCoefficientConstantMap E (objId Y) c) • (show M.val.obj (op (objId Y)) from s)) = _
        rw [M.val.map_smul]
        rfl }
  naturality M N u := by
    ext x
    exact (ConcreteCategory.congr_hom (u.val.naturality (sectionArrow j).op) x).symm

theorem openSectionPullback_factor (j : X ⟶ Y) [IsOpenImmersion j] :
    largeCoefficientSectionsMap E ((proetaleIdentityIsTerminal Y).from (ProEt.mk j)) ≫
      (componentSectionsIso E j).inv = openSectionPullback E j := by
  let e : (proetaleCompose j).obj (objId X) ≅ ProEt.mk j :=
    MorphismProperty.Over.isoMk (Iso.refl _) (by change 𝟙 X ≫ j = (𝟙 X ≫ j); rfl)
  let d := (proetaleIdentityIsTerminal Y).from (ProEt.mk j)
  ext M x
  change M.val.presheaf.map e.hom.op (M.val.presheaf.map d.op x) = M.val.presheaf.map (sectionArrow j).op x
  rw [← Functor.map_comp_apply]
  exact congrArg (fun u => M.val.presheaf.map u.op x) ((proetaleIdentityIsTerminal Y).hom_ext (e.hom ≫ d) (sectionArrow j))

variable (g : W ⟶ V) (j' : W ⟶ X) (j : V ⟶ Y) (f : X ⟶ Y)
    [IsOpenImmersion j'] [IsOpenImmersion j] (h : IsPullback g j' j f)
local notation "δ" => largeCoefficientOpenRestrictionPushforwardIso E g j' j f h

private theorem presheafPaths {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ AddCommGrpCat.{v})
    {X Y Z P Q : C} {f : X ⟶ Y} {g : Y ⟶ Z} {p : X ⟶ P} {q : P ⟶ Q} {r : Q ⟶ Z}
    (eq : f ≫ g = p ≫ q ≫ r) (x : F.obj (op Z)) :
    F.map f.op (F.map g.op x) = F.map p.op (F.map q.op (F.map r.op x)) := by
  have h := congrArg (fun t => F.map t.op x) eq
  simpa only [op_comp,Functor.map_comp_apply] using h

theorem openSections_cartesian :
    (largeCoefficientPushforwardGlobalSectionsIso E f).hom ≫ openSectionPullback E j' =
    Functor.whiskerLeft (df f) (openSectionPullback E j) ≫
      Functor.whiskerRight (δ).hom (S V) ≫ Functor.whiskerLeft (R j') (largeCoefficientPushforwardGlobalSectionsIso E g).hom := by
  let endf := (IsTerminal.isTerminalObj (proetaleBaseChange f) (objId Y)
    (proetaleIdentityIsTerminal Y)).uniqueUpToIso (proetaleIdentityIsTerminal X)
  let endg := (IsTerminal.isTerminalObj (proetaleBaseChange g) (objId V)
    (proetaleIdentityIsTerminal V)).uniqueUpToIso (proetaleIdentityIsTerminal W)
  let d := (proetaleCartesianRestrictionIso g j' j f h).hom.app (objId V)
  let left := sectionArrow j' ≫ endf.inv
  let right := (proetaleCompose j').map endg.inv ≫ d ≫ (proetaleBaseChange f).map (sectionArrow j)
  have fact : left = right :=
    (IsTerminal.isTerminalObj (proetaleBaseChange f) _ (proetaleIdentityIsTerminal Y)).hom_ext _ _
  ext M x
  change M.val.presheaf.map (sectionArrow j').op (M.val.presheaf.map endf.inv.op x) =
    M.val.presheaf.map ((proetaleCompose j').map endg.inv).op
      (M.val.presheaf.map d.op (M.val.presheaf.map ((proetaleBaseChange f).map (sectionArrow j)).op x))
  apply presheafPaths M.val.presheaf
  exact fact

theorem openUnit_cartesian :
    (R j).map (largeCoefficientUnitForward E f) ≫ (δ).hom.app (SheafOfModules.unit _) ≫
      (df g).map (coefficientOpenUnitRestrictionIso E j').hom =
    (coefficientOpenUnitRestrictionIso E j).hom ≫ largeCoefficientUnitForward E g := by
  ext A
  apply ContinuousMap.ext
  intro x
  let s : C(A.unop.left, ULift.{1} E) := 1
  change s ((pullback.fst (A.unop.hom ≫ j) f).base.hom
    ((proetaleCartesianRestrictionObjIso g j' j f h A.unop).hom.base.hom x)) =
    s ((pullback.fst A.unop.hom g).base.hom x)
  exact congrArg (fun r : (pullback A.unop.hom g : Scheme) ⟶ A.unop.left => s (r.base.hom x))
    (proetaleCartesianRestrictionObjIso_fst g j' j f h A.unop)

end Katz.FiniteCompact
