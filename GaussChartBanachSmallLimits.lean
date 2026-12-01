/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachEtaleTensor
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-! A completed-tensor pushout of strict Tate pairs induces a fiber
product of analytic tests. For two small étale neighborhoods it remains
small. These explicit products are preserved by the inclusion of the
small site into the big slice. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Katz.Affinoid Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
variable {L : Type} [Field L] {v : Valuation L NNReal} {P : Scheme.{0}} {p : P ⟶ Spec (.of L)}

theorem strictHom_ext {X Y : StrictTests v p} {f g : X ⟶ Y} (h : f.hom.val = g.hom.val) : f = g :=
  ObjectProperty.hom_ext _ (Subtype.ext h)

theorem strictTest_pushout {A B C Q : StrictTests v p} (a : A ⟶ B) (b : A ⟶ C) (l : B ⟶ Q) (r : C ⟶ Q)
    (po : IsPushout a.hom.val b.hom.val l.hom.val r.hom.val) : IsPushout a b l r := by
  have w : a ≫ l = b ≫ r := strictHom_ext po.w
  refine ⟨⟨w⟩,⟨PushoutCocone.isColimitAux' _ (fun s => ?_)⟩⟩
  have eq := congrArg (fun k : A ⟶ s.pt => k.hom.val) s.condition
  let d := po.desc s.inl.hom.val s.inr.hom.val eq
  let h := strictHomOver l s.inl d (po.inl_desc _ _ _)
  refine ⟨h,strictHom_ext (po.inl_desc _ _ _),strictHom_ext (po.inr_desc _ _ _),?_⟩
  intro m hl hr
  apply strictHom_ext
  apply po.hom_ext
  · exact (congrArg (fun k : B ⟶ s.pt => k.hom.val) hl).trans (po.inl_desc _ _ _).symm
  · exact (congrArg (fun k : C ⟶ s.pt => k.hom.val) hr).trans (po.inr_desc _ _ _).symm

variable (geo : StrictEtaleGeometry v) {U : (StrictTests v p)ᵒᵖ}

include geo in
theorem smallOver_pullback {X Y Z : SmallOver U} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ (W : SmallOver U) (l : W ⟶ X) (r : W ⟶ Y), IsPullback l r f g ∧
      IsPullback l.hom r.hom f.hom g.hom := by
  let a := f.hom.left.unop
  let b := g.hom.left.unop
  have fa := smallOver_map_standard geo f
  have gb := smallOver_map_standard geo g
  obtain ⟨t⟩ := geo.fiberProduct Z.obj.left.unop.obj.2.ground a.hom.val b.hom.val Z.obj.left.unop.property
    ((strict_ground a) ▸ X.obj.left.unop.property) ((strict_ground b) ▸ Y.obj.left.unop.property) fa
  let W : StrictTests v p := ⟨⟨t.pair,Test.restrict v p X.obj.left.unop.obj.2 t.left⟩,
    geo.stable _ _ _ _ X.obj.left.unop.property (t.standardLeft gb)⟩
  let l : X.obj.left.unop ⟶ W := ObjectProperty.homMk ⟨t.left,rfl⟩
  let r := strictHomOver b (a ≫ l) t.right t.pushout.w.symm
  have po := strictTest_pushout a b l r t.pushout
  let Q : SmallOver U := ⟨Over.mk (l.op ≫ X.obj.hom),.comp _ _ X.property (t.standardLeft gb)⟩
  let i : Q ⟶ X := ObjectProperty.homMk (Over.homMk l.op rfl)
  have rw' : r.op ≫ Y.obj.hom = l.op ≫ X.obj.hom := by
    rw [← Over.w g.hom,← Over.w f.hom,← Category.assoc,← Category.assoc]
    exact congrArg (fun k : op W ⟶ Z.obj.left => k ≫ Z.obj.hom) po.op.w
  let j : Q ⟶ Y := ObjectProperty.homMk (Over.homMk r.op rw')
  have big : IsPullback i.hom j.hom f.hom g.hom :=
    IsPullback.of_map_of_faithful (Over.forget U) po.op.flip
  exact ⟨Q,i,j,IsPullback.of_map_of_faithful (standardTestsOver U).ι big,big⟩

include geo in
theorem smallOver_hasPullbacks : HasPullbacks (SmallOver U) := by
  letI {X Y Z : SmallOver U} {f : X ⟶ Z} {g : Y ⟶ Z} : HasLimit (cospan f g) := by
    obtain ⟨Q,l,r,h,_⟩ := smallOver_pullback geo f g
    exact h.hasPullback
  exact hasPullbacks_of_hasLimit_cospan (SmallOver U)

include geo in
theorem smallOver_preservesPullbacks : PreservesLimitsOfShape WalkingCospan (standardTestsOver U).ι := by
  apply preservesLimitsOfShape_walkingCospan_of_forall_isPullback
  intro X Y Z f g _
  exact smallOver_pullback geo f g

include geo in
theorem smallOver_flat : RepresentablyFlat (standardTestsOver U).ι := by
  let F := (standardTestsOver U).ι
  letI : HasTerminal (SmallOver U) := (smallOver_isTerminal U).hasTerminal
  letI : HasPullbacks (SmallOver U) := smallOver_hasPullbacks geo
  letI : PreservesLimitsOfShape WalkingCospan F := smallOver_preservesPullbacks geo
  letI : PreservesLimit (Functor.empty.{0} _) F :=
    preservesTerminal_of_iso F ((F.mapIso (terminalIsTerminal.uniqueUpToIso (smallOver_isTerminal U))) ≪≫
      (Over.mkIdTerminal.uniqueUpToIso terminalIsTerminal))
  letI := preservesLimitsOfShape_pempty_of_preservesTerminal F
  letI : HasFiniteLimits (SmallOver U) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  letI : PreservesFiniteLimits F := preservesFiniteLimits_of_preservesTerminal_and_pullbacks F
  exact flat_of_preservesFiniteLimits F

end Katz.AnalyticSite
