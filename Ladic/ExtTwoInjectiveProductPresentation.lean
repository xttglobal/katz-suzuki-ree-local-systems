/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ExtOneProductComparison

/-! Degree-two Ext is presented by degree-one classes of the injective
cokernel. Positive-degree Ext of the injective middle term vanishes;
this also makes the boundary injective. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
universe u v w t
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

theorem extTwo_injective_boundary_surjective
    (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂]
    (Z : C) (x : Ext.{w} Z S.X₁ 2) :
    ∃ y : Ext.{w} Z S.X₃ 1, y.comp hS.extClass rfl = x :=
  Ext.covariant_sequence_exact₁ Z hS x (Ext.eq_zero_of_injective _) rfl

theorem extTwo_injective_boundary_injective
    (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂] (Z : C) :
    Function.Injective (hS.extClass.postcomp Z (by rfl : 1 + 1 = 2)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ Z hS x rfl hx
  have hy0 : y = 0 := Ext.eq_zero_of_injective y
  rw [hy0, Ext.zero_comp] at hy
  exact hy.symm

variable {I : Type t} [HasProductsOfShape I C]

theorem extTwoProductSequence_boundary_projection
    (S : I → ShortComplex C) (hS : ∀ i, (S i).ShortExact)
    (hP : (extOneProductSequence S).ShortExact) (Z : C)
    (q : Ext.{w} Z (∏ᶜ fun i => (S i).X₃) 1) (i : I) :
    (q.comp hP.extClass (by rfl : 1 + 1 = 2)).comp
        (Ext.mk₀ (Pi.π (fun i => (S i).X₁) i)) (add_zero 2) =
      (q.comp (Ext.mk₀ (Pi.π (fun i => (S i).X₃) i)) (add_zero 1)).comp
        (hS i).extClass (by rfl : 1 + 1 = 2) := by
  have hn : hP.extClass.comp (Ext.mk₀ (Pi.π (fun i => (S i).X₁) i))
      (add_zero 1) =
      (Ext.mk₀ (Pi.π (fun i => (S i).X₃) i)).comp (hS i).extClass (zero_add 1) :=
    hP.extClass_naturality (hS i) (extOneProductSequenceProjection S i)
  exact (Ext.comp_assoc_of_third_deg_zero q hP.extClass
    (Ext.mk₀ (Pi.π (fun i => (S i).X₁) i)) (by rfl : 1 + 1 = 2)).trans
      ((congrArg (fun b : Ext.{w} (∏ᶜ fun i => (S i).X₃) (S i).X₁ 1 =>
        q.comp b (by rfl : 1 + 1 = 2)) hn).trans
          (Ext.comp_assoc_of_second_deg_zero q
            (Ext.mk₀ (Pi.π (fun i => (S i).X₃) i))
            (hS i).extClass (by rfl : 1 + 1 = 2)).symm)

end Ladic
