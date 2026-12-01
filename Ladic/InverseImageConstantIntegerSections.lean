/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SheafIntegerSections
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Sites.Continuous

/-! The constant-integer comparison for an inverse-image adjunction
carries the adjunction unit applied to 1 to 1. The calculation is made
with abstract sites so it does not expand scheme constructions. -/

@[expose] public noncomputable section
universe u v
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local irreducible] Adjunction.leftAdjointUniq

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (G : C ⥤ D) [G.IsContinuous J K]
  {T : C} (hT : IsTerminal T) (hGT : IsTerminal (G.obj T))
  {L : Sheaf J Ab.{max u v} ⥤ Sheaf K Ab.{max u v}}
  (adj : L ⊣ G.sheafPushforwardContinuous Ab.{max u v} J K)

/-- The constant-sheaf adjunction unit is the sheafification unit at the
terminal object, as an equality of bundled abelian-group maps. -/
theorem constantIntegerSheafAdj_unit :
    (constantSheafAdj J Ab.{max u v} hT).unit.app
        (AddCommGrpCat.of (ULift.{max u v} ℤ)) =
      (toSheafify J ((Functor.const Cᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{max u v} ℤ)))).app (op T) := by
  rw [constantSheafAdj, Adjunction.comp_unit_app]
  exact Category.id_comp _

def inverseImageConstantIntegerIso :
    L.obj (constantIntegerSheaf (J := J)) ≅ constantIntegerSheaf (J := K) :=
  (Adjunction.leftAdjointUniq
    ((constantSheafAdj J Ab.{max u v} hT).comp adj)
    (constantSheafAdj K Ab.{max u v} hGT)).app
      (AddCommGrpCat.of (ULift.{max u v} ℤ))

theorem inverseImageConstantInteger_unit_one (U : C) :
    (inverseImageConstantIntegerIso G hT hGT adj).hom.hom.app (op (G.obj U))
        ((adj.unit.app (constantIntegerSheaf (J := J))).hom.app (op U)
          (constantIntegerSheafOne (op U))) =
      constantIntegerSheafOne (op (G.obj U)) := by
  let ZJ := constantIntegerSheaf (J := J)
  let ZK := constantIntegerSheaf (J := K)
  let e := inverseImageConstantIntegerIso G hT hGT adj
  let τ : ZJ ⟶ (G.sheafPushforwardContinuous Ab.{max u v} J K).obj ZK :=
    adj.unit.app ZJ ≫ (G.sheafPushforwardContinuous Ab.{max u v} J K).map e.hom
  have ht : τ.hom.app (op T) (constantIntegerSheafOne (op T)) =
      constantIntegerSheafOne (op (G.obj T)) := by
    have h := Adjunction.unit_leftAdjointUniq_hom_app
      ((constantSheafAdj J Ab.{max u v} hT).comp adj)
      (constantSheafAdj K Ab.{max u v} hGT)
      (AddCommGrpCat.of (ULift.{max u v} ℤ))
    rw [Adjunction.comp_unit_app, Category.assoc] at h
    change (constantSheafAdj J Ab.{max u v} hT).unit.app
        (AddCommGrpCat.of (ULift.{max u v} ℤ)) ≫
        (adj.unit.app ZJ).hom.app (op T) ≫ e.hom.hom.app (op (G.obj T)) =
      (constantSheafAdj K Ab.{max u v} hGT).unit.app
        (AddCommGrpCat.of (ULift.{max u v} ℤ)) at h
    rw [constantIntegerSheafAdj_unit hT, constantIntegerSheafAdj_unit hGT] at h
    exact congrArg (fun k : AddCommGrpCat.of (ULift.{max u v} ℤ) ⟶ ZK.obj.obj (op (G.obj T)) =>
      k (ULift.up (1 : ℤ))) h
  let a : U ⟶ T := hT.from U
  change τ.hom.app (op U) (constantIntegerSheafOne (op U)) = _
  calc
    _ = τ.hom.app (op U) (ZJ.obj.map a.op (constantIntegerSheafOne (op T))) :=
      congrArg (τ.hom.app (op U)) (constantIntegerSheafOne_naturality a.op).symm
    _ = ZK.obj.map (G.map a).op (τ.hom.app (op T) (constantIntegerSheafOne (op T))) :=
      ConcreteCategory.congr_hom (τ.hom.naturality a.op) (constantIntegerSheafOne (op T))
    _ = ZK.obj.map (G.map a).op (constantIntegerSheafOne (op (G.obj T))) :=
      congrArg (ZK.obj.map (G.map a).op) ht
    _ = _ := constantIntegerSheafOne_naturality (G.map a).op

end Ladic
