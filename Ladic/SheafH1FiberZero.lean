/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SheafH1FiberTorsor
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

/-! The torsor constructed from H1 has a compatible global section
exactly when the input class is zero. This is the zero-class part of the
classical correspondence in Stacks 03AG, proved through lifts into the
injective sheaf, without assuming the correspondence itself. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w
namespace Ladic

private theorem shortExact_boundary_zero_iff_lift {D : Type u} [Category.{v} D]
    [Abelian D] [HasExt.{w} D] (S : ShortComplex D) (hS : S.ShortExact)
    (Z : D) (q : Z ⟶ S.X₃) :
    (Ext.mk₀ q).comp hS.extClass (by rfl : 0 + 1 = 1) = 0 ↔
      ∃ a : Z ⟶ S.X₂, a ≫ S.g = q := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ Z hS (Ext.mk₀ q)
      (by rfl : 0 + 1 = 1) hx
    refine ⟨Ext.homEquiv₀ y, ?_⟩
    apply (Ext.mk₀_bijective Z S.X₃).injective
    rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
    exact hy
  · rintro ⟨a, rfl⟩
    rw [← Ext.mk₀_comp_mk₀_assoc, hS.comp_extClass, Ext.comp_zero]

private theorem extOnePresentation_zero_iff_lift {D : Type u} [Category.{v} D]
    [Abelian D] [EnoughInjectives D] [HasExt.{w} D]
    (Z F : D) (x : Ext.{w} Z F 1) :
    x = 0 ↔ ∃ a : Z ⟶ Injective.under F,
      a ≫ cokernel.π (Injective.ι F) = extOneInjectiveCokernelLift Z F x := by
  exact (Iff.of_eq (congrArg (fun y : Ext.{w} Z F 1 => y = 0)
    (extOneInjectiveCokernelLift_boundary Z F x)).symm).trans
      (shortExact_boundary_zero_iff_lift (injectiveCokernelSequence F)
        (injectiveCokernelSequence_shortExact F) Z (extOneInjectiveCokernelLift Z F x))

section Site
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

private def integerPresheafHomOfSections (M : Sheaf J Ab.{max u v})
    (s : ∀ U : Cᵒᵖ, M.obj.obj U)
    (hs : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), M.obj.map f (s U) = s V) :
    (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{max u v} ℤ)) ⟶ M.obj where
  app U := AddCommGrpCat.ofHom (uliftZMultiplesHom (M.obj.obj U) (s U))
  naturality {U V} f := by
    ext z
    change z.down • s V = (M.obj.map f).hom (z.down • s U)
    rw [map_zsmul, hs f]

private def integerSheafHomOfSections (M : Sheaf J Ab.{max u v})
    (s : ∀ U : Cᵒᵖ, M.obj.obj U)
    (hs : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), M.obj.map f (s U) = s V) :
    constantIntegerSheaf (J := J) ⟶ M :=
  ObjectProperty.homMk
    (sheafifyLift J (integerPresheafHomOfSections M s hs) M.property)

private theorem integerSheafHomOfSections_apply (M : Sheaf J Ab.{max u v})
    (s : ∀ U : Cᵒᵖ, M.obj.obj U)
    (hs : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), M.obj.map f (s U) = s V) (U : Cᵒᵖ) :
    (integerSheafHomOfSections M s hs).hom.app U (constantIntegerSheafOne U) = s U := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app
      (toSheafify_sheafifyLift J (integerPresheafHomOfSections M s hs) M.property) U)
    (ULift.up (1 : ℤ))
  change (integerSheafHomOfSections M s hs).hom.app U (constantIntegerSheafOne U) =
    (1 : ℤ) • s U at h
  simpa only [one_zsmul] using h

private theorem integerSheafHom_ext {M : Sheaf J Ab.{max u v}}
    (a b : constantIntegerSheaf (J := J) ⟶ M)
    (h : ∀ U : Cᵒᵖ, a.hom.app U (constantIntegerSheafOne U) = b.hom.app U (constantIntegerSheafOne U)) : a = b := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext J a.hom b.hom M.property
  apply NatTrans.ext
  funext U
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv (M.obj.obj U)).injective
  change a.hom.app U (constantIntegerSheafOne U) = b.hom.app U (constantIntegerSheafOne U)
  exact h U

/-- For an arbitrary sheaf map, lifting its constant-integer morphism is
exactly giving compatible sections of the fiber. -/
private theorem integerSheaf_lift_iff_fiber_section
    (S : ShortComplex (Sheaf J Ab.{max u v}))
    (q : constantIntegerSheaf (J := J) ⟶ S.X₃)
    (s : ∀ U : Cᵒᵖ, S.X₃.obj.obj U)
    (hs : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (s U) = s V)
    (hq : ∀ U, q.hom.app U (constantIntegerSheafOne U) = s U) :
    (∃ a : constantIntegerSheaf (J := J) ⟶ S.X₂, a ≫ S.g = q) ↔
      ∃ p : ∀ U : Cᵒᵖ, (shortExactSheafFiber S s hs).obj.obj U,
        ∀ {U V : Cᵒᵖ} (f : U ⟶ V),
          (shortExactSheafFiber S s hs).obj.map f (p U) = p V := by
  constructor
  · rintro ⟨a, ha⟩
    let p : ∀ U : Cᵒᵖ, (shortExactSheafFiber S s hs).obj.obj U := fun U =>
      ⟨a.hom.app U (constantIntegerSheafOne U), by
        have h := ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app U) ha)
          (constantIntegerSheafOne U)
        exact h.trans (hq U)⟩
    refine ⟨p, ?_⟩
    intro U V f
    apply Subtype.ext
    change S.X₂.obj.map f (a.hom.app U (constantIntegerSheafOne U)) =
      a.hom.app V (constantIntegerSheafOne V)
    calc
      _ = a.hom.app V ((constantIntegerSheaf (J := J)).obj.map f
          (constantIntegerSheafOne U)) :=
        (ConcreteCategory.congr_hom (a.hom.naturality f)
          (constantIntegerSheafOne U)).symm
      _ = _ := congrArg (a.hom.app V) (constantIntegerSheafOne_naturality f)
  · rintro ⟨p, hp⟩
    let t : ∀ U : Cᵒᵖ, S.X₂.obj.obj U := fun U => (p U).val
    have ht : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₂.obj.map f (t U) = t V := by
      intro U V f
      exact congrArg Subtype.val (hp f)
    refine ⟨integerSheafHomOfSections S.X₂ t ht, ?_⟩
    apply integerSheafHom_ext
    intro U
    change S.g.hom.app U
        ((integerSheafHomOfSections S.X₂ t ht).hom.app U (constantIntegerSheafOne U)) =
      q.hom.app U (constantIntegerSheafOne U)
    rw [integerSheafHomOfSections_apply, hq U]
    exact (p U).property

variable [EnoughInjectives (Sheaf J Ab.{max u v})]
  [HasExt.{max u v} (Sheaf J Ab.{max u v})]
  (F : Sheaf J Ab.{max u v}) (x : Sheaf.H.{max u v, max u v} F 1)

/-- The H1 fiber torsor has a compatible global section if and only if
the input cohomology class vanishes. -/
theorem sheafH1FiberTorsor_zero_iff_section :
    x = 0 ↔ ∃ p : ∀ U : Cᵒᵖ, (sheafH1FiberTorsor F x).carrier.obj.obj U,
      ∀ {U V : Cᵒᵖ} (f : U ⟶ V),
        (sheafH1FiberTorsor F x).carrier.obj.map f (p U) = p V :=
  (extOnePresentation_zero_iff_lift (constantIntegerSheaf (J := J)) F x).trans
    (integerSheaf_lift_iff_fiber_section (injectiveCokernelSequence F)
      (sheafH1PresentationMap F x) (sheafH1CokernelSection F x)
      (sheafH1CokernelSection_naturality F x) (fun _ => rfl))

end Site

/-- The zero-class criterion on the pro-etale site, with all injective
and Ext prerequisites supplied by its instances. -/
theorem proetaleH1FiberTorsor_zero_iff_section (X : Scheme.{u})
    (F : Sheaf (ProEt.topology X) Ab.{u + 1})
    (x : Sheaf.H.{u + 1, u + 1} F 1) :
    x = 0 ↔ ∃ p : ∀ U : X.ProEtᵒᵖ, (proetaleH1FiberTorsor X F x).carrier.obj.obj U,
      ∀ {U V : X.ProEtᵒᵖ} (f : U ⟶ V),
        (proetaleH1FiberTorsor X F x).carrier.obj.map f (p U) = p V :=
  sheafH1FiberTorsor_zero_iff_section F x

end Ladic
