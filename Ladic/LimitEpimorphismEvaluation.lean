/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic

/-! Testing epimorphisms of limits through exact evaluation functors. -/

@[expose] public noncomputable section
open CategoryTheory Limits
namespace Ladic

/-- If evaluation preserves limits and epimorphisms, and the target limit
functor preserves epimorphisms, an epi of diagrams remains epi after taking
the limit and evaluating. -/
theorem limitMap_epi_after_evaluation
    {I C D : Type*} [Category I] [Category C] [Category D]
    [HasPushouts C] [HasLimitsOfShape I C] [HasLimitsOfShape I D]
    [(lim (J := I) (C := D)).PreservesEpimorphisms]
    (E : C ⥤ D) [E.PreservesEpimorphisms] [PreservesLimitsOfShape I E]
    {F G : I ⥤ C} (f : F ⟶ G) [Epi f] : Epi (E.map (lim.map f)) := by
  letI : ((Functor.whiskeringRight I C D).obj E).PreservesEpimorphisms := {
    preserves φ _ := by
      change Epi (Functor.whiskerRight φ E)
      infer_instance }
  letI : (lim (J := I) (C := C) ⋙ E).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms.of_iso (preservesLimitNatIso E).symm
  exact inferInstanceAs (Epi ((lim (J := I) (C := C) ⋙ E).map f))

end Ladic
