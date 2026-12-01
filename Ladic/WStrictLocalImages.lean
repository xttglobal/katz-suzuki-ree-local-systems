/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NeighborhoodLocalImages
public import Ladic.NeighborhoodWeaklyEtale
public import Ladic.WStrictWeaklyEtale

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Olivier's theorem and surjective maximal localizations give local
representatives in a w-strictly local source, with no denominators left. -/
theorem wStrictLocal_weaklyEtale_local_images (C T : Type u)
    [CommRing C] [CommRing T] [Algebra C T] [Algebra.WeaklyEtale C T]
    (hC : IsWStrictLocalRing C)
    (hclosed : ∀ q : Ideal T, q.IsMaximal → (q.comap (algebraMap C T)).IsMaximal)
    (b : T) (q : Ideal T) [hq : q.IsMaximal] :
    ∃ c : C, ∃ t : T, t ∉ q ∧ t * (b - algebraMap C T c) = 0 := by
  let p := q.comap (algebraMap C T)
  haveI : p.IsMaximal := hclosed q hq
  let l := Localization.localRingHom p q (algebraMap C T) rfl
  obtain ⟨a, ha⟩ := (wStrictLocal_localRingHom_bijective C T hC p q rfl).surjective
    (algebraMap T (Localization.AtPrime q) b)
  obtain ⟨c, hc⟩ := splitOpenCovers_localization_surjective C hC.1.2 p a
  have he : algebraMap T (Localization.AtPrime q) (algebraMap C T c) =
      algebraMap T (Localization.AtPrime q) b := by
    rw [← Localization.localRingHom_to_map p q (algebraMap C T) rfl c, hc]
    exact ha
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists q.primeCompl (Localization.AtPrime q)).mp he
  refine ⟨c, t, t.property, ?_⟩
  rw [mul_sub, ht, sub_self]

/-- A weakly étale closed-point-preserving extension of a w-strictly
local ind-étale algebra stays ind-étale over the original base when the
target has split open covers. The proof constructs the presentation via
neighborhood evaluation and a finite partition. -/
theorem indEtale_of_wStrictLocal_intermediate (R C T : Type u)
    [CommRing R] [CommRing C] [CommRing T]
    [Algebra R C] [Algebra R T] [Algebra C T] [IsScalarTower R C T]
    [Algebra.WeaklyEtale C T] (hi : IsIndEtale R C)
    (hC : IsWStrictLocalRing C) (hT : HasSplitOpenCovers (PrimeSpectrum T))
    (hclosed : ∀ q : Ideal T, q.IsMaximal → (q.comap (algebraMap C T)).IsMaximal) :
    IsIndEtale R T := by
  haveI : Algebra.WeaklyEtale R C := indEtale_weaklyEtale R C hi
  haveI : Algebra.WeaklyEtale R T := Algebra.WeaklyEtale.trans R C T
  apply indEtale_of_weaklyEtale_evaluation_surjective R T
  apply etaleNeighborhoodEvaluation_surjective_of_local_images R C T hi hT
    (IsScalarTower.toAlgHom R C T)
  intro b q hq
  haveI := hq
  exact wStrictLocal_weaklyEtale_local_images C T hC hclosed b q

end Ladic
