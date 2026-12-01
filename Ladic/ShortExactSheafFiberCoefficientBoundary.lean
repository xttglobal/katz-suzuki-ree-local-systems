/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ShortExactSheafFiberCrossDifference
import Ladic.SheafIntegerSections
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-! A coefficient-equivariant fiber morphism identifies the target Ext
boundary with the original coefficient map of the source boundary. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Abelian Opposite
universe u v w

private theorem boundary_eq_of_difference_lift
    {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D]
    (S : ShortComplex D) (hS : S.ShortExact) (Z : D) (q r : Z ⟶ S.X₃)
    (a : Z ⟶ S.X₂) (ha : a ≫ S.g = r - q) :
    (Ext.mk₀ q).comp hS.extClass (by rfl : 0 + 1 = 1) =
      (Ext.mk₀ r).comp hS.extClass (by rfl : 0 + 1 = 1) := by
  have hr : r = a ≫ S.g + q := (eq_sub_iff_add_eq.mp ha).symm
  rw [hr, Ext.mk₀_add, Ext.add_comp, ← Ext.mk₀_comp_mk₀_assoc,
    hS.comp_extClass, Ext.comp_zero]
  exact (zero_add _).symm

theorem shortExactSheafFiberCoefficientHom_boundary
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasExt.{max u v} (Sheaf J Ab.{max u v})]
    (S T : ShortComplex (Sheaf J Ab.{max u v})) (hS : S.ShortExact) (hT : T.ShortExact)
    (ψ : S ⟶ T)
    (q : constantIntegerSheaf (J := J) ⟶ S.X₃)
    (r : constantIntegerSheaf (J := J) ⟶ T.X₃)
    (s : ∀ U : Cᵒᵖ, S.X₃.obj.obj U) (t : ∀ U : Cᵒᵖ, T.X₃.obj.obj U)
    (hs : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (s U) = s V)
    (ht : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), T.X₃.obj.map f (t U) = t V)
    (hq : ∀ U, q.hom.app U (constantIntegerSheafOne U) = s U)
    (hr : ∀ U, r.hom.app U (constantIntegerSheafOne U) = t U)
    (φ : AbelianSheafTorsor.CoefficientHom ψ.τ₁
      (shortExactSheafFiberTorsor S hS s hs) (shortExactSheafFiberTorsor T hT t ht)) :
    ((Ext.mk₀ q).comp hS.extClass (by rfl : 0+1=1)).comp
        (Ext.mk₀ ψ.τ₁) (by rfl : 1+0=1) =
      (Ext.mk₀ r).comp hT.extClass (by rfl : 0+1=1) := by
  obtain ⟨b, hb, hg⟩ := shortExactSheafFiberCrossHom_exists_difference_lift
    S T hS hT ψ s t hs ht φ
  let a := integerSheafHomOfSections T.X₂ b hb
  have ha : a ≫ T.g = r - q ≫ ψ.τ₃ := by
    apply integerSheafHom_ext
    intro U
    change T.g.hom.app U
        ((integerSheafHomOfSections T.X₂ b hb).hom.app U (constantIntegerSheafOne U)) =
      r.hom.app U (constantIntegerSheafOne U) -
        ψ.τ₃.hom.app U (q.hom.app U (constantIntegerSheafOne U))
    rw [integerSheafHomOfSections_apply, hq U, hr U]
    exact hg U
  rw [Ext.comp_assoc_of_third_deg_zero, hS.extClass_naturality hT ψ,
    Ext.mk₀_comp_mk₀_assoc]
  exact boundary_eq_of_difference_lift T hT _ (q ≫ ψ.τ₃) r a ha

end Ladic
