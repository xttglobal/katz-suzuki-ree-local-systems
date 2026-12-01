/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section
open TensorProduct IsLocalRing
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The tensor product of fields has at most one prime if either extension
is purely inseparable. Uses mathlib's special case of Stacks 0BRA. -/
theorem purelyInseparable_tensor_spectrum (k K L : Type*)
    [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (h : IsPurelyInseparable k K ∨ IsPurelyInseparable k L) :
    Subsingleton (PrimeSpectrum (K ⊗[k] L)) := by
  rcases h with h | h
  · letI := h
    haveI : Subsingleton (PrimeSpectrum (L ⊗[k] K)) :=
      (PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable k K L).injective.subsingleton
    exact (PrimeSpectrum.isHomeomorph_comap_of_bijective
      (f := (Algebra.TensorProduct.comm k L K).toRingHom)
      (Algebra.TensorProduct.comm k L K).bijective).injective.subsingleton
  · letI := h
    exact (PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable k L K).injective.subsingleton

/-- Tensoring residue fields over the local base agrees with tensoring over
its residue field; this requires no finiteness or integrality. -/
noncomputable def residueTensorEquiv (A B C : Type*)
    [CommRing A] [CommRing B] [CommRing C]
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing C]
    [Algebra A B] [Algebra A C]
    [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap A C)] :
    (ResidueField B ⊗[A] ResidueField C) ≃ₐ[ResidueField B]
      (ResidueField B ⊗[ResidueField A] ResidueField C) := by
  letI : CompatibleSMul A (ResidueField A) (ResidueField B) (ResidueField C) :=
    CompatibleSMul.of_algebraMap_surjective (ResidueField B) (ResidueField C)
      (residue_surjective (R := A))
  exact Algebra.TensorProduct.equivOfCompatibleSMul
    (ResidueField A) A (ResidueField B) (ResidueField B) (ResidueField C)

theorem residueTensor_spectrum (A B C : Type*)
    [CommRing A] [CommRing B] [CommRing C]
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing C]
    [Algebra A B] [Algebra A C]
    [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap A C)]
    (h : IsPurelyInseparable (ResidueField A) (ResidueField B) ∨
      IsPurelyInseparable (ResidueField A) (ResidueField C)) :
    Subsingleton (PrimeSpectrum (ResidueField B ⊗[A] ResidueField C)) := by
  haveI := purelyInseparable_tensor_spectrum (ResidueField A)
    (ResidueField B) (ResidueField C) h
  exact (PrimeSpectrum.isHomeomorph_comap_of_bijective
    (f := (residueTensorEquiv A B C).symm.toRingHom)
    (residueTensorEquiv A B C).symm.bijective).injective.subsingleton

end Ladic
