/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-! The Ext-defined cohomology sequence of a short exact abelian sheaf
sequence. Its maps and boundary are the Yoneda maps. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
universe u v w r
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasExt.{r} (Sheaf J AddCommGrpCat.{w})]
  (S : ShortComplex (Sheaf J AddCommGrpCat.{w})) (hS : S.ShortExact)

def sheafCohomologyBoundary (i : ℕ) : S.X₃.H i →+ S.X₁.H (i + 1) :=
  hS.extClass.postcomp
    ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift ℤ))) rfl

theorem sheafCohomologyBoundary_apply (i : ℕ) (x : S.X₃.H i) :
    sheafCohomologyBoundary S hS i x = x.comp hS.extClass rfl := rfl

def sheafCohomologySixTermSequence (i : ℕ) : ComposableArrows AddCommGrpCat.{r} 5 :=
  Ext.covariantSequence
    ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift ℤ)))
      hS i (i + 1) rfl

theorem sheafCohomologySixTermSequence_exact (i : ℕ) :
    (sheafCohomologySixTermSequence S hS i).Exact :=
  Ext.covariantSequence_exact _ hS i (i + 1) rfl

include hS in
theorem sheafCohomologyZero_inclusion_injective :
    Function.Injective (Sheaf.H.map S.f 0) := by
  letI := hS.mono_f
  exact Ext.postcomp_mk₀_injective_of_mono _ S.f

include hS in
theorem sheafCohomology_exact_at_middle (i : ℕ) :
    Function.Exact (Sheaf.H.map S.f i) (Sheaf.H.map S.g i) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₂' _ hS i)

theorem sheafCohomology_exact_at_quotient (i : ℕ) :
    Function.Exact (Sheaf.H.map S.g i) (sheafCohomologyBoundary S hS i) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₃' _ hS i (i + 1) rfl)

theorem sheafCohomology_exact_at_boundary (i : ℕ) :
    Function.Exact (sheafCohomologyBoundary S hS i) (Sheaf.H.map S.f (i + 1)) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₁' _ hS i (i + 1) rfl)

end Ladic
