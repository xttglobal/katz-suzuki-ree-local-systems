/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.InverseTowerDifferenceEvaluation
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-! A sectionwise surjective inverse tower of abelian sheaves has the usual
short exact sequence from its limit to its two countable products. -/

@[expose] public noncomputable section
open CategoryTheory Limits Opposite
universe v u w
namespace Ladic
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (F : ℕᵒᵖ ⥤ Sheaf J Ab.{w})

/-- This uses sectionwise surjectivity, a stronger verified condition than
merely assuming the sheaf transition maps are epimorphisms. -/
theorem inverseTowerDifferenceSheaf_epi
    (hF : ∀ (n : ℕ) (U : Cᵒᵖ), Function.Surjective
      ((F.map (homOfLE (Nat.le_succ n)).op).hom.app U)) :
    Epi (inverseTowerDifference F) := by
  letI (U : Cᵒᵖ) :
      Epi (((sheafToPresheaf J Ab.{w}).map (inverseTowerDifference F)).app U) :=
    inverseTowerDifference_epi_after_evaluation
      (sheafToPresheaf J Ab.{w} ⋙ (evaluation Cᵒᵖ Ab.{w}).obj U) F (fun n => hF n U)
  exact (sheafToPresheaf J Ab.{w}).epi_of_epi_map
    (NatTrans.epi_of_epi_app _)

variable [HasSheafify J Ab.{w}]

theorem inverseTowerDifferenceSheaf_shortExact (c : Cone F) (hc : IsLimit c)
    (hF : ∀ (n : ℕ) (U : Cᵒᵖ), Function.Surjective
      ((F.map (homOfLE (Nat.le_succ n)).op).hom.app U)) :
    (inverseTowerDifferenceComplex F c).ShortExact := by
  letI := inverseTowerDifferenceSheaf_epi J F hF
  exact inverseTowerDifferenceComplex_shortExact F c hc

end Ladic
