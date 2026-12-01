/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExtOneProductPresentation

/-! Ext¹ commutes with exact products in an abelian category with enough
injectives. The equivalence is the canonical map given by the product
projections, and has no compactness assumption on its first argument. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
universe u v w t
namespace Ladic
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {I : Type t} [HasProductsOfShape I C]

/-- The canonical comparison induced by all product projections. -/
def extOneProductComparison (Z : C) (F : I → C) :
    Ext.{w} Z (∏ᶜ F) 1 →+ (∀ i, Ext.{w} Z (F i) 1) where
  toFun x i := x.comp (Ext.mk₀ (Pi.π F i)) (by rfl : 1 + 0 = 1)
  map_zero' := by funext i; simp only [Ext.zero_comp, Pi.zero_apply]
  map_add' x y := by funext i; exact Ext.add_comp x y _ _

@[simp] theorem extOneProductComparison_apply (Z : C) (F : I → C)
    (x : Ext.{w} Z (∏ᶜ F) 1) (i : I) :
    extOneProductComparison Z F x i =
      x.comp (Ext.mk₀ (Pi.π F i)) (by rfl : 1 + 0 = 1) := rfl

variable [EnoughInjectives C] [HasExactLimitsOfShape (Discrete I) C]

/-- Every family of Ext¹ classes is represented by a product boundary. -/
theorem extOneProductComparison_surjective (Z : C) (F : I → C) :
    Function.Surjective (extOneProductComparison Z F) := by
  intro x
  let S : I → ShortComplex C := fun i => injectiveCokernelSequence (F i)
  have hS : ∀ i, (S i).ShortExact := fun i => injectiveCokernelSequence_shortExact (F i)
  have hP := extOneProductSequence_shortExact S hS
  let q (i : I) : Z ⟶ (S i).X₃ := extOneInjectiveCokernelLift Z (F i) (x i)
  refine ⟨(Ext.mk₀ (Pi.lift q)).comp hP.extClass (by rfl : 0 + 1 = 1), ?_⟩
  funext i
  change ((Ext.mk₀ (Pi.lift q)).comp hP.extClass (by rfl : 0 + 1 = 1)).comp
    (Ext.mk₀ (Pi.π F i)) (by rfl : 1 + 0 = 1) = x i
  have h := extOneProductSequence_boundary_projection S hS hP Z (Pi.lift q) i
  rw [Pi.lift_π] at h
  exact h.trans (extOneInjectiveCokernelLift_boundary Z (F i) (x i))

/-- If every projection vanishes, lift each boundary coordinate through its
injective middle term and assemble the lifts using the product property. -/
theorem extOneProductComparison_injective (Z : C) (F : I → C) :
    Function.Injective (extOneProductComparison Z F) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let S : I → ShortComplex C := fun i => injectiveCokernelSequence (F i)
  have hS : ∀ i, (S i).ShortExact := fun i => injectiveCokernelSequence_shortExact (F i)
  have hP := extOneProductSequence_shortExact S hS
  letI : Injective (extOneProductSequence S).X₂ := by
    change Injective (∏ᶜ fun i => Injective.under (F i))
    infer_instance
  obtain ⟨q, hq⟩ := extOne_boundary_surjective (extOneProductSequence S) hP Z x
  have hz (i : I) : (Ext.mk₀ (q ≫ Pi.π (fun i => (S i).X₃) i)).comp
      (hS i).extClass (by rfl : 0 + 1 = 1) = 0 := by
    exact (extOneProductSequence_boundary_projection S hS hP Z q i).symm.trans
      ((congrArg (fun y : Ext.{w} Z (∏ᶜ F) 1 =>
        y.comp (Ext.mk₀ (Pi.π F i)) (by rfl : 1 + 0 = 1)) hq).trans
          (congrFun hx i))
  choose a ha using fun i => (extOne_boundary_zero_iff (S i) (hS i) Z
    (q ≫ Pi.π (fun i => (S i).X₃) i)).mp (hz i)
  have hp : (Ext.mk₀ q).comp hP.extClass (by rfl : 0 + 1 = 1) = 0 := by
    apply (extOne_boundary_zero_iff (extOneProductSequence S) hP Z q).mpr
    refine ⟨Pi.lift a, ?_⟩
    apply Pi.hom_ext
    intro i
    change (Pi.lift a ≫ Limits.Pi.map (fun i => (S i).g)) ≫
      Pi.π (fun i => (S i).X₃) i = q ≫ Pi.π (fun i => (S i).X₃) i
    rw [Category.assoc, Pi.map_π, ← Category.assoc, Pi.lift_π]
    exact ha i
  exact hq.symm.trans hp

/-- The canonical comparison is an additive equivalence for exact products. -/
def extOneProductEquiv (Z : C) (F : I → C) :
    Ext.{w} Z (∏ᶜ F) 1 ≃+ (∀ i, Ext.{w} Z (F i) 1) :=
  AddEquiv.ofBijective (extOneProductComparison Z F)
    ⟨extOneProductComparison_injective Z F, extOneProductComparison_surjective Z F⟩

/-- The proved equivalence retains precisely the product projection maps. -/
@[simp] theorem extOneProductEquiv_apply (Z : C) (F : I → C)
    (x : Ext.{w} Z (∏ᶜ F) 1) (i : I) :
    extOneProductEquiv Z F x i =
      x.comp (Ext.mk₀ (Pi.π F i)) (by rfl : 1 + 0 = 1) := rfl

end Ladic
