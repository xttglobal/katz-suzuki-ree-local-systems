/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CommAlgFilteredColimit
public import Ladic.FormallyEtaleColimit
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.CategoryTheory.Limits.Shapes.Products

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- An ind-étale algebra is a small filtered colimit of étale algebras. -/
def IsIndEtale : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
    (F : J ⥤ CommAlgCat.{u} R), (∀ j, Algebra.Etale R (F.obj j)) ∧
      Nonempty (colimit F ≅ CommAlgCat.of R S)

theorem etale_isIndEtale [Algebra.Etale R S] : IsIndEtale R S := by
  refine ⟨Discrete PUnit.{u + 1}, inferInstance, inferInstance,
    Discrete.functor (fun _ : PUnit.{u + 1} => CommAlgCat.of R S),
    fun _ => inferInstanceAs (Algebra.Etale R S), ?_⟩
  exact ⟨coproductUniqueIso (fun _ : PUnit.{u + 1} => CommAlgCat.of R S)⟩

/-- Flatness of an ind-étale algebra is derived from its presentation. -/
theorem indEtale_flat (h : IsIndEtale R S) : Module.Flat R S := by
  obtain ⟨J, hJ, hfiltered, F, hF, ⟨e⟩⟩ := h
  letI := hJ
  haveI := hfiltered
  haveI := hF
  haveI (j : J) : Module.Flat R (F.obj j) := inferInstance
  haveI := commAlg_flat_filtered_colimit R F
  exact Module.Flat.of_linearEquiv (CommAlgCat.algEquivOfIso e).symm.toLinearEquiv

/-- Unique infinitesimal lifting for an ind-étale algebra is derived from its presentation. -/
theorem indEtale_formallyEtale (h : IsIndEtale R S) : Algebra.FormallyEtale R S := by
  obtain ⟨J, hJ, hfiltered, F, hF, ⟨e⟩⟩ := h
  letI := hJ
  haveI := hfiltered
  haveI := hF
  haveI (j : J) : Algebra.FormallyEtale R (F.obj j) := inferInstance
  haveI := formallyEtale_colimit R F
  exact Algebra.FormallyEtale.of_equiv (CommAlgCat.algEquivOfIso e)

theorem indEtale_etale_of_finitePresentation (h : IsIndEtale R S)
    [Algebra.FinitePresentation R S] : Algebra.Etale R S := by
  haveI := indEtale_formallyEtale R S h
  exact ⟨inferInstance, inferInstance⟩

theorem etale_iff_indEtale_and_finitePresentation :
    Algebra.Etale R S ↔ IsIndEtale R S ∧ Algebra.FinitePresentation R S := by
  constructor
  · intro h
    exact ⟨etale_isIndEtale R S, inferInstance⟩
  · rintro ⟨h, hp⟩
    exact indEtale_etale_of_finitePresentation R S h

end Ladic
