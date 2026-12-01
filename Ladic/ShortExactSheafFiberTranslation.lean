/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SheafIntegerSections
public import Mathlib.Tactic.Abel

/-! Equal Ext boundaries give equivariant isomorphisms between fiber
torsors, by lifting their difference and translating. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
universe u v w
namespace Ladic

/-- Equality of connecting classes means the difference lifts. -/
theorem shortExact_equal_boundaries_lift_difference
    {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D]
    (S : ShortComplex D) (hS : S.ShortExact) (Z : D) (q r : Z ⟶ S.X₃)
    (h : (Ext.mk₀ q).comp hS.extClass (by rfl : 0 + 1 = 1) =
      (Ext.mk₀ r).comp hS.extClass (by rfl : 0 + 1 = 1)) :
    ∃ a : Z ⟶ S.X₂, a ≫ S.g = r - q := by
  apply (shortExact_boundary_zero_iff_lift S hS Z (r - q)).mp
  rw [sub_eq_add_neg, Ext.mk₀_add, Ext.mk₀_neg, Ext.add_comp, Ext.neg_comp, h]
  exact add_neg_cancel _

section Site
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Composition of equivariant sheaf morphisms. -/
def AbelianSheafTorsor.Hom.comp {F : Sheaf J Ab.{max u v}}
    {P Q R : AbelianSheafTorsor F} (f : AbelianSheafTorsor.Hom P Q)
    (g : AbelianSheafTorsor.Hom Q R) : AbelianSheafTorsor.Hom P R where
  hom := f.hom ≫ g.hom
  equivariant a p := by
    change g.hom.hom.app _ (f.hom.hom.app _ (P.act a p)) = _
    rw [f.equivariant, g.equivariant]
    rfl

/-- Translation by a compatible lift of t-s between fiber torsors. -/
def shortExactSheafFiberTranslation
    (S : ShortComplex (Sheaf J Ab.{max u v})) (hS : S.ShortExact)
    (s t : ∀ U : Cᵒᵖ, S.X₃.obj.obj U)
    (hs : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (s U) = s V)
    (ht : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (t U) = t V)
    (b : ∀ U : Cᵒᵖ, S.X₂.obj.obj U)
    (hb : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₂.obj.map f (b U) = b V)
    (hg : ∀ U, S.g.hom.app U (b U) = t U - s U) :
    AbelianSheafTorsor.Hom (shortExactSheafFiberTorsor S hS s hs)
      (shortExactSheafFiberTorsor S hS t ht) where
  hom := ObjectProperty.homMk {
    app U := ↾fun p => by
      change {a : S.X₂.obj.obj U // S.g.hom.app U a = s U} at p
      refine ⟨b U + p.val, ?_⟩
      change (S.g.hom.app U).hom (b U + p.val) = t U
      rw [map_add, hg, p.property, sub_add_cancel]
    naturality {U V} f := by
      ext p
      apply Subtype.ext
      change {a : S.X₂.obj.obj U // S.g.hom.app U a = s U} at p
      change b V + S.X₂.obj.map f p.val = (S.X₂.obj.map f).hom (b U + p.val)
      rw [map_add, hb] }
  equivariant {U} a p := by
    apply Subtype.ext
    change {a : S.X₂.obj.obj U // S.g.hom.app U a = s U} at p
    change b U + (S.f.hom.app U a + p.val) = S.f.hom.app U a + (b U + p.val)
    abel

/-- Equal boundaries produce an equivariant fiber morphism. -/
theorem shortExactSheafFiberHom_of_boundary_eq
    [HasExt.{max u v} (Sheaf J Ab.{max u v})]
    (S : ShortComplex (Sheaf J Ab.{max u v})) (hS : S.ShortExact)
    (q r : constantIntegerSheaf (J := J) ⟶ S.X₃)
    (s t : ∀ U : Cᵒᵖ, S.X₃.obj.obj U)
    (hs : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (s U) = s V)
    (ht : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (t U) = t V)
    (hq : ∀ U, q.hom.app U (constantIntegerSheafOne U) = s U)
    (hr : ∀ U, r.hom.app U (constantIntegerSheafOne U) = t U)
    (h : (Ext.mk₀ q).comp hS.extClass (by rfl : 0 + 1 = 1) =
      (Ext.mk₀ r).comp hS.extClass (by rfl : 0 + 1 = 1)) :
    Nonempty (AbelianSheafTorsor.Hom (shortExactSheafFiberTorsor S hS s hs)
      (shortExactSheafFiberTorsor S hS t ht)) := by
  obtain ⟨a, ha⟩ := shortExact_equal_boundaries_lift_difference S hS _ q r h
  let b := fun U => a.hom.app U (constantIntegerSheafOne U)
  have hb : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₂.obj.map f (b U) = b V := by
    intro U V f
    exact (ConcreteCategory.congr_hom (a.hom.naturality f)
      (constantIntegerSheafOne U)).symm.trans
        (congrArg (a.hom.app V) (constantIntegerSheafOne_naturality f))
  refine ⟨shortExactSheafFiberTranslation S hS s t hs ht b hb ?_⟩
  intro U
  have hU := ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app U) ha)
    (constantIntegerSheafOne U)
  change S.g.hom.app U (b U) = r.hom.app U (constantIntegerSheafOne U) -
    q.hom.app U (constantIntegerSheafOne U) at hU
  exact hU.trans (congrArg₂ (fun a b => a - b) (hr U) (hq U))

end Site
end Ladic
