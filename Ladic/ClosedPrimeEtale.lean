/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.LocalProperties.Submodule
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.RingTheory.Smooth.Fiber

/-! Closed-prime unramifiedness makes the global differential module
zero. For a flat finitely presented algebra this gives étaleness. -/
@[expose] public noncomputable section
namespace Ladic

theorem formallyUnramified_of_closedPrimes (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B]
    (h : ∀ (P : Ideal B) [P.IsMaximal], Algebra.IsUnramifiedAt A P) :
    Algebra.FormallyUnramified A B := by
  apply (Algebra.formallyUnramified_iff A B).mpr
  exact Module.subsingleton_of_localization_maximal
    (fun (P : Ideal B) [P.IsMaximal] => Ω[Localization.AtPrime P⁄A])
    (fun (P : Ideal B) [P.IsMaximal] =>
      KaehlerDifferential.map A A B (Localization.AtPrime P))
    (fun P _ => by
      letI := h P
      infer_instance)

theorem etale_of_closedPrimes (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.FinitePresentation A B] [Module.Flat A B]
    (h : ∀ (P : Ideal B) [P.IsMaximal], Algebra.IsUnramifiedAt A P) :
    Algebra.Etale A B := by
  letI := formallyUnramified_of_closedPrimes A B h
  exact Algebra.Etale.of_formallyUnramified_of_flat

end Ladic
