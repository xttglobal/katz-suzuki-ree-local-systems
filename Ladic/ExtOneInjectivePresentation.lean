/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
Every Ext1 class is a connecting class for an injective embedding. This is
the dimension-shifting step in the classical cohomology-to-torsor
construction (Stacks 03AG), not a postulated classification of extensions.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
universe u v w
namespace Ladic
variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]

/-- The injective embedding and its categorical cokernel. -/
def injectiveCokernelSequence (F : C) : ShortComplex C :=
  ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
    (cokernel.condition (Injective.ι F))

theorem injectiveCokernelSequence_shortExact (F : C) :
    (injectiveCokernelSequence F).ShortExact := by
  unfold injectiveCokernelSequence
  exact { exact := ShortComplex.exact_cokernel (Injective.ι F) }

variable [HasExt.{w} C]

/-- A degree-one Ext class comes from a morphism into the cokernel of an
injective embedding. -/
theorem extOne_exists_injectiveCokernel_lift (Z F : C) (x : Ext.{w} Z F 1) :
    ∃ q : Z ⟶ cokernel (Injective.ι F),
      (Ext.mk₀ q).comp (injectiveCokernelSequence_shortExact F).extClass
        (by rfl : 0 + 1 = 1) = x := by
  haveI : Injective (injectiveCokernelSequence F).X₂ := by
    change Injective (Injective.under F)
    infer_instance
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ Z
    (injectiveCokernelSequence_shortExact F) x (Ext.eq_zero_of_injective _) (by rfl : 0 + 1 = 1)
  refine ⟨Ext.homEquiv₀ y, ?_⟩
  exact (congrArg (fun z : Ext.{w} Z (cokernel (Injective.ι F)) 0 =>
    z.comp (injectiveCokernelSequence_shortExact F).extClass (by rfl : 0 + 1 = 1))
      (Ext.mk₀_homEquiv₀_apply y)).trans hy

/-- Choose a morphism presenting the specified Ext class. Its origin
equation is proved below and is retained by the torsor construction. -/
def extOneInjectiveCokernelLift (Z F : C) (x : Ext.{w} Z F 1) :
    Z ⟶ cokernel (Injective.ι F) :=
  (extOne_exists_injectiveCokernel_lift Z F x).choose

theorem extOneInjectiveCokernelLift_boundary (Z F : C) (x : Ext.{w} Z F 1) :
    (Ext.mk₀ (extOneInjectiveCokernelLift Z F x)).comp
      (injectiveCokernelSequence_shortExact F).extClass (by rfl : 0 + 1 = 1) = x :=
  (extOne_exists_injectiveCokernel_lift Z F x).choose_spec

end Ladic
