/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachSmallSlice

/-! The small slice of analytic tests over a fixed affinoid remembers
precisely its maps of underlying Tate pairs. The base point and its
algebraic compactification are determined by the structure morphism. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Ladic Katz.Affinoid
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000
variable {L : Type} [Field L] {v : Valuation L NNReal} {P : Scheme.{0}} {p : P ⟶ Spec (.of L)}
variable (U : (StrictTests v p)ᵒᵖ)

def smallPairForget : SmallOver U ⥤ (TatePair.Neighborhood U.unop.obj.1)ᵒᵖ where
  obj X := op ⟨Under.mk X.obj.hom.unop.hom.val,X.property⟩
  map {X Y} f := (ObjectProperty.homMk (Under.homMk f.hom.left.unop.hom.val
    (congrArg (fun k : X.obj.left ⟶ U => k.unop.hom.val) (Over.w f.hom)))).op

def strictHomOver {T X Y : StrictTests v p} (a : T ⟶ X) (b : T ⟶ Y) (g : X.obj.1 ⟶ Y.obj.1)
    (sq : a.hom.val ≫ g = b.hom.val) : X ⟶ Y := by
  refine ObjectProperty.homMk ⟨g,?_⟩
  change Test.restrict v p X.obj.2 g = Y.obj.2
  rw [← show Test.restrict v p T.obj.2 a.hom.val = X.obj.2 from a.hom.property,
    ← Test.restrict_comp,sq]
  exact b.hom.property

def smallPairForgetFullyFaithful : (smallPairForget U).FullyFaithful where
  preimage {X Y} g := by
    let h := strictHomOver Y.obj.hom.unop X.obj.hom.unop g.unop.hom.right (Under.w g.unop.hom)
    refine ObjectProperty.homMk (Over.homMk h.op ?_)
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply Subtype.ext
    exact Under.w g.unop.hom
  map_preimage g := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Under.UnderMorphism.ext rfl))
  preimage_map g := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Subtype.ext rfl))))

/-- Closure of strict affinoid algebras under rational localization
and finite étale extension. -/
def StrictStandardStable (v : Valuation L NNReal) : Prop :=
  ∀ (M N : TatePair.{0}) (u : L →+* M.ring) (g : M ⟶ N), Strict v M u →
    TatePair.StandardMap g → Strict v N (g.map.comp u)

def asSmallTest (stable : StrictStandardStable v) (Y : TatePair.Neighborhood U.unop.obj.1) : SmallOver U := by
  let N : StrictTests v p := ⟨⟨Y.obj.right,Test.restrict v p U.unop.obj.2 Y.obj.hom⟩,
    stable _ _ _ _ U.unop.property Y.property⟩
  let i : U.unop ⟶ N := ObjectProperty.homMk ⟨Y.obj.hom,rfl⟩
  exact ⟨Over.mk i.op,Y.property⟩

def smallPairEquivalence (stable : StrictStandardStable v) :
    SmallOver U ≌ (TatePair.Neighborhood U.unop.obj.1)ᵒᵖ := by
  let F := smallPairForget U
  letI : F.Full := (smallPairForgetFullyFaithful U).full
  letI : F.Faithful := (smallPairForgetFullyFaithful U).faithful
  letI : F.EssSurj := ⟨fun Y => ⟨asSmallTest U stable Y.unop,⟨
    (ObjectProperty.isoMk _ (Under.isoMk (Iso.refl _) (by simp))).op⟩⟩⟩
  letI : F.IsEquivalence := {}
  exact F.asEquivalence

end Katz.AnalyticSite
