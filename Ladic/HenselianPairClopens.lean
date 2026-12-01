/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianPairIdempotents
public import Mathlib.RingTheory.Spectrum.Prime.Topology

@[expose] public section
open TopologicalSpace
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Clopen subsets of the spectrum are unchanged by quotienting by a henselian ideal. -/
noncomputable def henselianPairClopensOrderIso (R : Type u) [CommRing R]
    (I : Ideal R) [HenselianRing R I] :
    Clopens (PrimeSpectrum R) ≃o Clopens (PrimeSpectrum (R ⧸ I)) :=
  PrimeSpectrum.isIdempotentElemEquivClopens.symm.trans
    ((henselianPairIdempotentsOrderIso R I).trans PrimeSpectrum.isIdempotentElemEquivClopens)

/-- The clopen comparison is the inverse image along the quotient spectrum map. -/
theorem henselianPairClopensOrderIso_apply (R : Type u) [CommRing R]
    (I : Ideal R) [HenselianRing R I] (s : Clopens (PrimeSpectrum R)) :
    (henselianPairClopensOrderIso R I s : Set (PrimeSpectrum (R ⧸ I))) =
      PrimeSpectrum.comap (Ideal.Quotient.mk I) ⁻¹' (s : Set (PrimeSpectrum R)) := by
  obtain ⟨e, rfl⟩ := PrimeSpectrum.isIdempotentElemEquivClopens.surjective s
  simp only [henselianPairClopensOrderIso, OrderIso.trans_apply, OrderIso.symm_apply_apply,
    PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply,
    henselianPairIdempotentsOrderIso_apply]
  rfl

/-- Every clopen in the quotient spectrum has a unique clopen lift. -/
theorem henselianPair_clopen_lift (R : Type u) [CommRing R]
    (I : Ideal R) [HenselianRing R I] (t : Clopens (PrimeSpectrum (R ⧸ I))) :
    ∃! s : Clopens (PrimeSpectrum R),
      PrimeSpectrum.comap (Ideal.Quotient.mk I) ⁻¹' (s : Set (PrimeSpectrum R)) = t := by
  let E := henselianPairClopensOrderIso R I
  refine ⟨E.symm t, ?_, ?_⟩
  · change PrimeSpectrum.comap (Ideal.Quotient.mk I) ⁻¹'
      (E.symm t : Set (PrimeSpectrum R)) = (t : Set (PrimeSpectrum (R ⧸ I)))
    rw [← henselianPairClopensOrderIso_apply]
    exact congrArg SetLike.coe (E.apply_symm_apply t)
  · intro s hs
    apply E.injective
    apply Clopens.ext
    rw [henselianPairClopensOrderIso_apply, hs]
    exact (congrArg SetLike.coe (E.apply_symm_apply t)).symm

end Ladic
