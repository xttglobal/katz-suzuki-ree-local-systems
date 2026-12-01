/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExtOneProductComparison
public import Ladic.InverseTowerDifference
public import Ladic.AdditiveTorsionTower

/-! The Ext¹ comparison for an inverse tower. Its precise hypotheses are the
short exact product-difference sequence and surjectivity on Hom from the
fixed first argument. These are conditions to discharge for the coefficient
tower, not an assumed cohomology/limit comparison. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
universe u v w
namespace Ladic
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  [HasProductsOfShape ℕ C] (Z : C) (F : ℕᵒᵖ ⥤ C)

/-- The degree-one Ext transition map. -/
def extOneTowerTransition (n : ℕ) :
    Ext.{w} Z (F.obj (op (n + 1))) 1 →+ Ext.{w} Z (F.obj (op n)) 1 :=
  (Ext.mk₀ (F.map (homOfLE (Nat.le_succ n)).op)).postcomp Z (by rfl : 1 + 0 = 1)

/-- Any cone induces compatible Ext classes via its projections. -/
def extOneTowerComparison (c : Cone F) :
    Ext.{w} Z c.pt 1 →+
      compatibleSequenceSubgroup (fun n => Ext.{w} Z (F.obj (op n)) 1)
        (extOneTowerTransition Z F) where
  toFun x := ⟨fun n => x.comp (Ext.mk₀ (c.π.app (op n))) (by rfl : 1 + 0 = 1), by
    intro n
    change (x.comp (Ext.mk₀ (c.π.app (op (n + 1)))) (by rfl : 1 + 0 = 1)).comp
      (Ext.mk₀ (F.map (homOfLE (Nat.le_succ n)).op)) (by rfl : 1 + 0 = 1) = _
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      c.w (homOfLE (Nat.le_succ n)).op]⟩
  map_zero' := by
    apply Subtype.ext
    funext n
    change (0 : Ext.{w} Z c.pt 1).comp (Ext.mk₀ (c.π.app (op n)))
      (by rfl : 1 + 0 = 1) = 0
    simp only [Ext.zero_comp]
  map_add' x y := by
    apply Subtype.ext
    funext n
    change (x + y).comp (Ext.mk₀ (c.π.app (op n))) (by rfl : 1 + 0 = 1) =
      x.comp (Ext.mk₀ (c.π.app (op n))) (by rfl : 1 + 0 = 1) +
        y.comp (Ext.mk₀ (c.π.app (op n))) (by rfl : 1 + 0 = 1)
    exact Ext.add_comp x y _ _

/-- The comparison factors through Ext of the categorical product. -/
theorem extOneTowerComparison_val (c : Cone F) (x : Ext.{w} Z c.pt 1) :
    (extOneTowerComparison Z F c x).val =
      extOneProductComparison Z (fun n : ℕ => F.obj (op n))
        (x.comp (Ext.mk₀ (inverseTowerConeInclusion F c)) (by rfl : 1 + 0 = 1)) := by
  funext n
  change x.comp (Ext.mk₀ (c.π.app (op n))) (by rfl : 1 + 0 = 1) =
    (x.comp (Ext.mk₀ (inverseTowerConeInclusion F c)) (by rfl : 1 + 0 = 1)).comp
      (Ext.mk₀ (Pi.π (fun n : ℕ => F.obj (op n)) n)) (by rfl : 1 + 0 = 1)
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    inverseTowerConeInclusion_π]

/-- On Ext coordinates, the difference morphism is exactly 1-shift. -/
theorem extOneTowerDifference_coordinate
    (x : Ext.{w} Z (∏ᶜ fun n : ℕ => F.obj (op n)) 1) (n : ℕ) :
    extOneProductComparison Z (fun n : ℕ => F.obj (op n))
        (x.comp (Ext.mk₀ (inverseTowerDifference F)) (by rfl : 1 + 0 = 1)) n =
      extOneProductComparison Z (fun n : ℕ => F.obj (op n)) x n -
        extOneTowerTransition Z F n
          (extOneProductComparison Z (fun n : ℕ => F.obj (op n)) x (n + 1)) := by
  change (x.comp (Ext.mk₀ (inverseTowerDifference F)) (by rfl : 1 + 0 = 1)).comp
    (Ext.mk₀ (Pi.π (fun n : ℕ => F.obj (op n)) n)) (by rfl : 1 + 0 = 1) = _
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    inverseTowerDifference_π]
  have hsub (a b : (∏ᶜ fun n : ℕ => F.obj (op n)) ⟶ F.obj (op n)) :
      Ext.mk₀ (a - b) = Ext.mk₀ a - Ext.mk₀ b :=
    (Ext.addEquiv₀.symm :
      ((∏ᶜ fun k : ℕ => F.obj (op k)) ⟶ F.obj (op n)) ≃+
        Ext.{w} (∏ᶜ fun k : ℕ => F.obj (op k)) (F.obj (op n)) 0).map_sub a b
  rw [hsub, sub_eq_add_neg, Ext.comp_add, Ext.comp_neg]
  change x.comp (Ext.mk₀ (Pi.π (fun n : ℕ => F.obj (op n)) n)) _ +
      -(x.comp (Ext.mk₀ (Pi.π (fun n : ℕ => F.obj (op n)) (n + 1) ≫
        F.map (homOfLE (Nat.le_succ n)).op)) _) = _
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero]
  rw [← sub_eq_add_neg]
  rfl

variable [EnoughInjectives C] [HasExactLimitsOfShape (Discrete ℕ) C]

/-- Short exactness yields surjectivity onto all compatible Ext classes. -/
theorem extOneTowerComparison_surjective (c : Cone F)
    (hS : (inverseTowerDifferenceComplex F c).ShortExact) :
    Function.Surjective (extOneTowerComparison Z F c) := by
  intro x
  let y := (extOneProductEquiv Z (fun n : ℕ => F.obj (op n))).symm x.val
  have hy : extOneProductComparison Z (fun n : ℕ => F.obj (op n)) y = x.val :=
    (extOneProductEquiv Z (fun n : ℕ => F.obj (op n))).apply_symm_apply x.val
  have hz : y.comp (Ext.mk₀ (inverseTowerDifference F)) (by rfl : 1 + 0 = 1) = 0 := by
    apply extOneProductComparison_injective Z (fun n : ℕ => F.obj (op n))
    funext n
    rw [extOneTowerDifference_coordinate, hy]
    rw [map_zero]
    change x.val n - extOneTowerTransition Z F n (x.val (n + 1)) = 0
    exact sub_eq_zero.mpr (x.property n).symm
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₂ Z hS y hz
  refine ⟨z, ?_⟩
  apply Subtype.ext
  exact (extOneTowerComparison_val Z F c z).trans
    ((congrArg (extOneProductComparison Z (fun n : ℕ => F.obj (op n))) hz).trans hy)

/-- Surjectivity of the Hom difference kills the degree-zero boundary, so the
canonical comparison is injective. -/
theorem extOneTowerComparison_injective (c : Cone F)
    (hS : (inverseTowerDifferenceComplex F c).ShortExact)
    (h0 : Function.Surjective (fun q : Z ⟶ ∏ᶜ (fun n : ℕ => F.obj (op n)) =>
      q ≫ inverseTowerDifference F)) :
    Function.Injective (extOneTowerComparison Z F c) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hz : x.comp (Ext.mk₀ (inverseTowerConeInclusion F c))
      (by rfl : 1 + 0 = 1) = 0 := by
    apply extOneProductComparison_injective Z (fun n : ℕ => F.obj (op n))
    exact (extOneTowerComparison_val Z F c x).symm.trans
      ((congrArg Subtype.val hx).trans
        (map_zero (extOneProductComparison Z (fun n : ℕ => F.obj (op n)))).symm)
  obtain ⟨q, hq⟩ := Ext.covariant_sequence_exact₁ Z hS x hz (by rfl : 0 + 1 = 1)
  have hzero : (Ext.mk₀ (Ext.homEquiv₀ q)).comp hS.extClass
      (by rfl : 0 + 1 = 1) = 0 :=
    (extOne_boundary_zero_iff (inverseTowerDifferenceComplex F c) hS Z
      (Ext.homEquiv₀ q)).mpr (h0 (Ext.homEquiv₀ q))
  rw [Ext.mk₀_homEquiv₀_apply, hq] at hzero
  exact hzero

/-- The canonical Ext¹/compatible-sequence equivalence, once both the
short-exact tower sequence and Hom difference surjectivity are proved. -/
def extOneTowerEquiv (c : Cone F)
    (hS : (inverseTowerDifferenceComplex F c).ShortExact)
    (h0 : Function.Surjective (fun q : Z ⟶ ∏ᶜ (fun n : ℕ => F.obj (op n)) =>
      q ≫ inverseTowerDifference F)) :
    Ext.{w} Z c.pt 1 ≃+
      compatibleSequenceSubgroup (fun n => Ext.{w} Z (F.obj (op n)) 1)
        (extOneTowerTransition Z F) :=
  AddEquiv.ofBijective (extOneTowerComparison Z F c)
    ⟨extOneTowerComparison_injective Z F c hS h0,
      extOneTowerComparison_surjective Z F c hS⟩

@[simp] theorem extOneTowerEquiv_apply (c : Cone F)
    (hS : (inverseTowerDifferenceComplex F c).ShortExact)
    (h0 : Function.Surjective (fun q : Z ⟶ ∏ᶜ (fun n : ℕ => F.obj (op n)) =>
      q ≫ inverseTowerDifference F)) (x : Ext.{w} Z c.pt 1) (n : ℕ) :
    (extOneTowerEquiv Z F c hS h0 x).val n =
      x.comp (Ext.mk₀ (c.π.app (op n))) (by rfl : 1 + 0 = 1) := rfl

end Ladic
