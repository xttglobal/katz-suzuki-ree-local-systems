/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianGeometricComposition
import Ladic.SheafH1FiberZero
import Ladic.SheafIntegerSections

/-! The restriction of an H¹-class to the chart of a site is zero
exactly when its torsor has a section on that chart. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite Ladic Katz.FiniteCoefficients
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] (u : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K] [u.IsCocontinuous J K]
local instance chartGrothendieck : IsGrothendieckAbelian.{1} (Sheaf J Ab.{1}) := by
  have : EssentiallySmall.{1} C := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
local notation "R" => u.sheafPushforwardContinuous Ab.{1} J K
local notation "L" => reductionInverseImage u J K Ab.{1}
local notation "Z" => AddCommGrpCat.of (ULift.{1} ℤ)
local instance restrictionLeft : (R).IsLeftAdjoint := (u.sheafAdjunctionCocontinuous Ab.{1} J K).isLeftAdjoint
local instance restrictionRight : (R).IsRightAdjoint := (u.sheafAdjunctionContinuous Ab.{1} J K).isRightAdjoint
local instance restrictionAdditive : (R).Additive := { map_add := by intros; rfl }
local instance chartLeft : (L).IsLeftAdjoint := (reductionAdjunction u J K Ab.{1}).isLeftAdjoint
local instance chartAdditive : (L).Additive := Functor.additive_of_preserves_binary_products L

def geometricInverseImageLiteralIso : L ≅ R :=
  Functor.isoWhiskerLeft R (asIso (sheafificationAdjunction J Ab.{1}).counit) ≪≫ Functor.rightUnitor _

theorem geometricTorsionLiteral_zero_iff (Λ : Ab.{1}) (i : ℕ)
    (x : ((constantSheaf K Ab.{1}).obj Λ).H.{1} i) :
    geometricCohomology u J K Λ i x = 0 ↔ (x.mapExactFunctor R : Ext.{1} _ _ i) = 0 := by
  let d := reductionConstantIso u J K Ab.{1}
  let e := geometricInverseImageLiteralIso u J K
  have h := ext_mapExactFunctor_higher_naturality L R e.hom i x
  change ((Ext.mk₀ (d.inv.app Z)).comp (x.mapExactFunctor L) (zero_add i)).comp (Ext.mk₀ (d.hom.app Λ)) (add_zero i) = 0 ↔ _
  rw [postIso_ext_zero_iff,preIso_ext_zero_iff,← preIso_ext_zero_iff (e.hom.app _) i,← h,postIso_ext_zero_iff]

private theorem boundary_zero_iff_lift {B : Type*} [Category* B] [Abelian B] [HasExt.{1} B]
    (S : ShortComplex B) (hS : S.ShortExact) {A : B} (q : A ⟶ S.X₃) :
    (Ext.mk₀ q).comp hS.extClass (by rfl : 0 + 1 = 1) = 0 ↔ ∃ a : A ⟶ S.X₂, a ≫ S.g = q := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := Ext.covariant_sequence_exact₃ A hS (Ext.mk₀ q) rfl h
    refine ⟨Ext.homEquiv₀ y,?_⟩
    apply (Ext.mk₀_bijective A S.X₃).injective
    rw [← Ext.mk₀_comp_mk₀,Ext.mk₀_homEquiv₀_apply]
    exact hy
  · rintro ⟨a,rfl⟩
    rw [← Ext.mk₀_comp_mk₀_assoc,hS.comp_extClass,Ext.comp_zero]

theorem literalRestriction_zero_iff_torsor_section {T : C} (ht : IsTerminal T)
    (M : Sheaf K Ab.{1}) (x : M.H.{1} 1) :
    (x.mapExactFunctor R : Ext.{1} _ _ 1) = 0 ↔ Nonempty ((sheafH1FiberTorsor M x).carrier.obj.obj (op (u.obj T))) := by
  let S := injectiveCokernelSequence M
  let q := sheafH1PresentationMap M x
  let d := (u.pushforwardContinuousSheafificationCompatibility Ab.{1} J K).app ((Functor.const Dᵒᵖ).obj Z)
  have coord (U : Cᵒᵖ) : d.hom.hom.app U (constantIntegerSheafOne (J := J) U) = constantIntegerSheafOne (J := K) (u.op.obj U) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (u.toSheafify_pullbackSheafificationCompatibility Ab.{1} J K ((Functor.const Dᵒᵖ).obj Z)) U) (ULift.up 1)
  have hx := sheafH1PresentationMap_boundary M x
  change (Ext.mk₀ q).comp (injectiveCokernelSequence_shortExact M).extClass rfl = x at hx
  conv_lhs => rw [← hx,Ext.mapExactFunctor_comp,Ext.mapExactFunctor_mk₀,Ext.mapExactFunctor_extClass]
  refine (boundary_zero_iff_lift (S.map (R)) ((injectiveCokernelSequence_shortExact M).map_of_exact (R)) ((R).map q)).trans ?_
  constructor
  · rintro ⟨a,ha⟩
    let t := constantIntegerSheafOne (J := K) (op (u.obj T))
    exact ⟨⟨a.hom.app (op T) t,ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg InducedCategory.Hom.hom ha) (op T)) t⟩⟩
  · rintro ⟨p⟩
    let A := (sheafH1FiberTorsor M x).carrier
    let z (V : Cᵒᵖ) := A.obj.map (u.map (ht.from V.unop)).op p
    let s (V : Cᵒᵖ) : ((R).obj S.X₂).obj.obj V := (z V).val
    have hs {U V : Cᵒᵖ} (f : U ⟶ V) : ((R).obj S.X₂).obj.map f (s U) = s V := by
      apply congrArg Subtype.val (show A.obj.map (u.op.map f) (z U) = z V from ?_)
      rw [show A.obj.map (u.op.map f) (z U) = A.obj.map ((u.map (ht.from U.unop)).op ≫ u.op.map f) p from (ConcreteCategory.congr_hom (A.obj.map_comp _ _) p).symm]
      change A.obj.map ((u.map (ht.from U.unop)).op ≫ (u.map f.unop).op) p = A.obj.map (u.map (ht.from V.unop)).op p
      rw [← op_comp,← u.map_comp,ht.hom_ext (f.unop ≫ ht.from U.unop) (ht.from V.unop)]
    let a := integerSheafHomOfSections ((R).obj S.X₂) s hs
    refine ⟨d.inv ≫ a,?_⟩
    apply (cancel_epi d.hom).mp
    simp only [Category.assoc,Iso.hom_inv_id_assoc]
    apply integerSheafHom_ext
    intro U
    change S.g.hom.app _ (a.hom.app U (constantIntegerSheafOne U)) = q.hom.app _ (d.hom.hom.app U (constantIntegerSheafOne U))
    rw [coord,show a.hom.app U (constantIntegerSheafOne U) = s U from integerSheafHomOfSections_apply _ _ _ U]
    exact (z U).property

end Katz.AnalyticSite
