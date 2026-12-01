/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section

namespace Ladic

/-- A localization which is local is also the localization at the
contraction of its maximal ideal. -/
theorem localLocalization_at_comap {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [IsLocalRing A] (M : Submonoid R) [IsLocalization M A] :
    IsLocalization
      ((IsLocalRing.maximalIdeal A).comap (algebraMap R A)).primeCompl A := by
  apply IsLocalization.of_le M
  · intro r hr
    have hu := IsLocalization.map_units A (⟨r, hr⟩ : M)
    simpa only [Ideal.mem_primeCompl_iff, Ideal.mem_comap,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] using hu
  · intro r hr
    simpa only [Ideal.mem_primeCompl_iff, Ideal.mem_comap,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] using hr

end Ladic
