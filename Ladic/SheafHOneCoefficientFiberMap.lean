/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SheafHOneTorsorCoefficientClass
import Ladic.ShortExactSheafFiberCoefficientHomOfLift
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-! The H1 coefficient morphism has a coefficient-equivariant fiber map. Its
presentation correction is obtained from Ext exactness, without any supplied
lift or transition compatibility. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Abelian Opposite
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem shortExactPresentationDifference_exists_lift
    {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D]
    (T : ShortComplex D) (hT : T.ShortExact) (Z : D) (q r : Z ⟶ T.X₃)
    (h : (Ext.mk₀ q).comp hT.extClass (zero_add 1) =
      (Ext.mk₀ r).comp hT.extClass (zero_add 1)) :
    ∃ a : Z ⟶ T.X₂, a ≫ T.g = r - q := by
  let δ := hT.extClass.postcomp Z (zero_add 1)
  have hm : Ext.mk₀ (r-q) = Ext.mk₀ r - Ext.mk₀ q :=
    (Ext.addEquiv₀ (X := Z) (Y := T.X₃)).symm.map_sub r q
  have hz : (Ext.mk₀ (r-q)).comp hT.extClass (zero_add 1) = 0 := by
    change δ (Ext.mk₀ (r-q)) = 0
    rw [hm, map_sub]
    change (Ext.mk₀ r).comp hT.extClass (zero_add 1) -
      (Ext.mk₀ q).comp hT.extClass (zero_add 1) = 0
    rw [h, sub_self]
  obtain ⟨e, he⟩ := Ext.covariant_sequence_exact₃ Z hT (Ext.mk₀ (r-q)) (zero_add 1) hz
  refine ⟨Ext.homEquiv₀ e, ?_⟩
  apply (Ext.mk₀_bijective Z T.X₃).injective
  calc
    Ext.mk₀ (Ext.homEquiv₀ e ≫ T.g) =
        (Ext.mk₀ (Ext.homEquiv₀ e)).comp (Ext.mk₀ T.g) (zero_add 0) :=
      (Ext.mk₀_comp_mk₀ _ _).symm
    _ = e.comp (Ext.mk₀ T.g) (zero_add 0) :=
      congrArg (fun z => z.comp (Ext.mk₀ T.g) (zero_add 0)) (Ext.mk₀_homEquiv₀_apply e)
    _ = Ext.mk₀ (r-q) := he

def sheafHOneCoefficientFiberMap
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [EnoughInjectives (Sheaf J Ab.{max u v})]
    [HasExt.{max u v} (Sheaf J Ab.{max u v})]
    (F G : Sheaf J Ab.{max u v}) (f : F ⟶ G)
    (x : Sheaf.H.{max u v,max u v} F 1) :
    AbelianSheafTorsor.CoefficientHom f
      (sheafH1FiberTorsor F x) (sheafH1FiberTorsor G (Sheaf.H.map f 1 x)) := by
  let S : ShortComplex (Sheaf J Ab.{max u v}) := injectiveCokernelSequence F
  let T : ShortComplex (Sheaf J Ab.{max u v}) := injectiveCokernelSequence G
  let hS : S.ShortExact := injectiveCokernelSequence_shortExact F
  let hT : T.ShortExact := injectiveCokernelSequence_shortExact G
  let d : S ⟶ T := shortExactToInjectiveCokernel S hS G f
  let y : Sheaf.H.{max u v,max u v} G 1 := Sheaf.H.map f 1 x
  let q : constantIntegerSheaf (J := J) ⟶ T.X₃ := sheafH1PresentationMap F x ≫ d.τ₃
  let r : constantIntegerSheaf (J := J) ⟶ T.X₃ := sheafH1PresentationMap G y
  let s (U : Cᵒᵖ) : S.X₃.obj.obj U := sheafH1CokernelSection F x U
  let t (U : Cᵒᵖ) : T.X₃.obj.obj U := sheafH1CokernelSection G y U
  have hs {U V : Cᵒᵖ} (g : U ⟶ V) : S.X₃.obj.map g (s U) = s V :=
    sheafH1CokernelSection_naturality F x g
  have ht {U V : Cᵒᵖ} (g : U ⟶ V) : T.X₃.obj.map g (t U) = t V :=
    sheafH1CokernelSection_naturality G y g
  have hn : (Ext.mk₀ q).comp hT.extClass (zero_add 1) =
      (Ext.mk₀ r).comp hT.extClass (zero_add 1) := by
    calc
      _ = ((Ext.mk₀ (sheafH1PresentationMap F x)).comp hS.extClass (zero_add 1)).comp
          (Ext.mk₀ f) (add_zero 1) :=
        shortExact_presentation_boundary_naturality S T hS hT _ d
      _ = y := congrArg (fun z : Sheaf.H.{max u v,max u v} F 1 =>
        z.comp (Ext.mk₀ f) (add_zero 1)) (sheafH1PresentationMap_boundary F x)
      _ = _ := (sheafH1PresentationMap_boundary G y).symm
  let h := shortExactPresentationDifference_exists_lift T hT _ q r hn
  let a : constantIntegerSheaf (J := J) ⟶ T.X₂ := Classical.choose h
  have ha : a ≫ T.g = r - q := Classical.choose_spec h
  let b (U : Cᵒᵖ) : T.X₂.obj.obj U := a.hom.app U (constantIntegerSheafOne U)
  have hb {U V : Cᵒᵖ} (g : U ⟶ V) : T.X₂.obj.map g (b U) = b V := by
    exact (ConcreteCategory.congr_hom (a.hom.naturality g) (constantIntegerSheafOne U)).symm.trans
      (congrArg (a.hom.app V) (constantIntegerSheafOne_naturality (J := J) g))
  have hg (U : Cᵒᵖ) : T.g.hom.app U (b U) =
      t U - d.τ₃.hom.app U (s U) := by
    have he := ConcreteCategory.congr_hom
      (congrArg (fun k : constantIntegerSheaf (J := J) ⟶ T.X₃ => k.hom.app U) ha)
      (constantIntegerSheafOne U)
    change T.g.hom.app U (b U) =
      t U - d.τ₃.hom.app U (s U) at he
    exact he
  exact shortExactSheafFiberCoefficientHomOfLift S T hS hT d s t hs ht b hb hg

end Ladic
