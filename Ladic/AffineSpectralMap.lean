/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Spectral.Hom

@[expose] public section
universe u
namespace Ladic

/-- The prime-spectrum map of a ring homomorphism is spectral.
Compact opens are finite unions of principal opens, so their inverse
images are again compact opens. -/
theorem primeSpectrum_comap_isSpectralMap (R B : Type u)
    [CommRing R] [CommRing B] (f : R →+* B) :
    IsSpectralMap (PrimeSpectrum.comap f) := by
  classical
  refine ⟨PrimeSpectrum.continuous_comap f, ?_⟩
  intro U hU hc
  obtain ⟨t, rfl⟩ := PrimeSpectrum.isCompact_isOpen_iff.mp ⟨hc, hU⟩
  apply (PrimeSpectrum.isCompact_isOpen_iff.mpr ?_).1
  refine ⟨t.image f, ?_⟩
  rw [Set.preimage_compl, PrimeSpectrum.preimage_comap_zeroLocus]
  simp only [Finset.coe_image]

end Ladic
