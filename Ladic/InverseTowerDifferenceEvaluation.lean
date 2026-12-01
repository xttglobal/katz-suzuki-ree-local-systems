/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.InverseTowerDifferenceAb
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Product-preserving additive evaluation transports the difference map to
the difference map of the evaluated inverse tower. -/

@[expose] public noncomputable section
open CategoryTheory Limits Opposite
universe v₁ v₂ u₁ u₂ w
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ D]

theorem inverseTowerDifference_piComparison (E : C ⥤ D) [E.Additive]
    (F : ℕᵒᵖ ⥤ C) :
    E.map (inverseTowerDifference F) ≫ piComparison E (fun n : ℕ => F.obj (op n)) =
      piComparison E (fun n : ℕ => F.obj (op n)) ≫ inverseTowerDifference (F ⋙ E) := by
  apply Pi.hom_ext
  intro n
  have hδ : inverseTowerDifference (F ⋙ E) ≫
      Pi.π (fun b : ℕ => E.obj (F.obj (op b))) n =
        Pi.π (fun b : ℕ => E.obj (F.obj (op b))) n -
          Pi.π (fun b : ℕ => E.obj (F.obj (op b))) (n + 1) ≫
            E.map (F.map (homOfLE (Nat.le_succ n)).op) :=
    inverseTowerDifference_π (F ⋙ E) n
  simp only [Category.assoc, hδ, piComparison_comp_π,
    Preadditive.comp_sub, piComparison_comp_π_assoc]
  rw [← E.map_comp, inverseTowerDifference_π, Functor.map_sub, Functor.map_comp] <;> rfl

/-- An additive product-preserving evaluation sees an epic difference map
whenever the evaluated transition maps are surjective. -/
theorem inverseTowerDifference_epi_after_evaluation
    (E : C ⥤ Ab.{w}) [E.Additive] [PreservesLimitsOfShape (Discrete ℕ) E]
    (F : ℕᵒᵖ ⥤ C)
    (hF : ∀ n, Function.Surjective
      (E.map (F.map (homOfLE (Nat.le_succ n)).op))) :
    Epi (E.map (inverseTowerDifference F)) := by
  letI : Epi (inverseTowerDifference (F ⋙ E)) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr
      (inverseTowerDifferenceAb_surjective (F ⋙ E) hF)
  letI : IsIso (piComparison E (fun n : ℕ => F.obj (op n))) := inferInstance
  apply (epi_comp_iff_of_isIso (E.map (inverseTowerDifference F))
    (piComparison E (fun n : ℕ => F.obj (op n)))).mp
  rw [inverseTowerDifference_piComparison]
  exact (epi_comp_iff_of_epi (piComparison E (fun n : ℕ => F.obj (op n)))
    (inverseTowerDifference (F ⋙ E))).mpr inferInstance

end Ladic
