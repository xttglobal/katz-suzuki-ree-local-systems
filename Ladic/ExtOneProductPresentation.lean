/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExtOneInjectivePresentation
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-! Product presentations used to compare Ext¹ with exact products. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
universe u v w t
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type t} [HasProductsOfShape I C]

/-- The product of a family of short complexes, with product maps. -/
def extOneProductSequence (S : I → ShortComplex C) : ShortComplex C :=
  ShortComplex.mk (X₁ := ∏ᶜ fun i => (S i).X₁)
    (X₂ := ∏ᶜ fun i => (S i).X₂) (X₃ := ∏ᶜ fun i => (S i).X₃)
    (Limits.Pi.map fun i => (S i).f) (Limits.Pi.map fun i => (S i).g) (by
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, Pi.map_π, Pi.map_π_assoc, (S i).zero, comp_zero,
      zero_comp])

/-- Projection is a morphism of short complexes. -/
def extOneProductSequenceProjection (S : I → ShortComplex C) (i : I) :
    extOneProductSequence S ⟶ S i :=
  ShortComplex.homMk (Pi.π (fun i => (S i).X₁) i)
    (Pi.π (fun i => (S i).X₂) i) (Pi.π (fun i => (S i).X₃) i)
    (Pi.map_π (fun i => (S i).f) i).symm
    (Pi.map_π (fun i => (S i).g) i).symm

/-- Exact products preserve these short-exact presentations. The kernel
property is proved directly, and exactness supplies preservation of the epi. -/
theorem extOneProductSequence_shortExact [HasExactLimitsOfShape (Discrete I) C]
    (S : I → ShortComplex C) (hS : ∀ i, (S i).ShortExact) :
    (extOneProductSequence S).ShortExact := by
  letI : ∀ i, Mono (S i).f := fun i => (hS i).mono_f
  letI : ∀ i, Epi (S i).g := fun i => (hS i).epi_g
  let φ : Discrete.functor (fun i => (S i).X₂) ⟶
      Discrete.functor (fun i => (S i).X₃) :=
    Discrete.natTrans fun i => (S i.as).g
  letI : ∀ i, Epi (φ.app i) := fun i => by
    change Epi (S i.as).g
    infer_instance
  letI : Epi φ := NatTrans.epi_of_epi_app φ
  haveI : Epi (extOneProductSequence S).g := by
    change Epi ((lim (J := Discrete I) (C := C)).map φ)
    infer_instance
  haveI : Mono (extOneProductSequence S).f := by
    change Mono (Limits.Pi.map fun i => (S i).f)
    infer_instance
  refine { exact := (extOneProductSequence S).exact_of_f_is_kernel ?_ }
  apply KernelFork.IsLimit.ofι'
  intro T k hk
  have hki (i : I) : (k ≫ Pi.π (fun i => (S i).X₂) i) ≫ (S i).g = 0 := by
    have h := congrArg (fun a => a ≫ Pi.π (fun i => (S i).X₃) i) hk
    simpa only [extOneProductSequence, Category.assoc, Pi.map_π, zero_comp] using h
  let a (i : I) := (hS i).exact.fIsKernel.lift (KernelFork.ofι _ (hki i))
  refine ⟨Pi.lift a, ?_⟩
  apply Pi.hom_ext
  intro i
  change (Pi.lift a ≫ Limits.Pi.map (fun i => (S i).f)) ≫
    Pi.π (fun i => (S i).X₂) i = k ≫ Pi.π (fun i => (S i).X₂) i
  rw [Category.assoc, Pi.map_π, ← Category.assoc, Pi.lift_π]
  exact Fork.IsLimit.lift_ι (hS i).exact.fIsKernel

section Boundary
variable [HasExt.{w} C]

/-- An injective middle term presents every degree-one Ext class. -/
theorem extOne_boundary_surjective (S : ShortComplex C) (hS : S.ShortExact)
    [Injective S.X₂] (Z : C) (x : Ext.{w} Z S.X₁ 1) :
    ∃ q : Z ⟶ S.X₃, (Ext.mk₀ q).comp hS.extClass (by rfl : 0 + 1 = 1) = x := by
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ Z hS x
    (Ext.eq_zero_of_injective _) (by rfl : 0 + 1 = 1)
  refine ⟨Ext.homEquiv₀ y, ?_⟩
  exact (congrArg (fun z : Ext.{w} Z S.X₃ 0 =>
    z.comp hS.extClass (by rfl : 0 + 1 = 1)) (Ext.mk₀_homEquiv₀_apply y)).trans hy

/-- Vanishing of a boundary is precisely a lift through the middle term. -/
theorem extOne_boundary_zero_iff (S : ShortComplex C) (hS : S.ShortExact)
    (Z : C) (q : Z ⟶ S.X₃) :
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

/-- The boundary of the product presentation commutes with its projections. -/
theorem extOneProductSequence_boundary_projection
    (S : I → ShortComplex C) (hS : ∀ i, (S i).ShortExact)
    (hP : (extOneProductSequence S).ShortExact) (Z : C)
    (q : Z ⟶ ∏ᶜ (fun i => (S i).X₃)) (i : I) :
    ((Ext.mk₀ q).comp hP.extClass (by rfl : 0 + 1 = 1)).comp
        (Ext.mk₀ (Pi.π (fun i => (S i).X₁) i)) (by rfl : 1 + 0 = 1) =
      (Ext.mk₀ (q ≫ Pi.π (fun i => (S i).X₃) i)).comp
        (hS i).extClass (by rfl : 0 + 1 = 1) := by
  have hn : hP.extClass.comp (Ext.mk₀ (Pi.π (fun i => (S i).X₁) i))
      (by rfl : 1 + 0 = 1) =
      (Ext.mk₀ (Pi.π (fun i => (S i).X₃) i)).comp (hS i).extClass
        (by rfl : 0 + 1 = 1) :=
    hP.extClass_naturality (hS i) (extOneProductSequenceProjection S i)
  exact (Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ q) hP.extClass
    (Ext.mk₀ (Pi.π (fun i => (S i).X₁) i)) (by rfl : 0 + 1 = 1)).trans
      ((congrArg (fun b : Ext.{w} (∏ᶜ fun i => (S i).X₃) (S i).X₁ 1 =>
        (Ext.mk₀ q).comp b (by rfl : 0 + 1 = 1)) hn).trans
          (Ext.mk₀_comp_mk₀_assoc q (Pi.π (fun i => (S i).X₃) i)
            (hS i).extClass))

end Boundary
end Ladic
