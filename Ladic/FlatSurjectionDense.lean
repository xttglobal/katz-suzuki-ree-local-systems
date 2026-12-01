/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WeaklyEtaleAlgebra
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Spectrum.Prime.Topology

@[expose] public section
namespace Ladic

/-- A pure ideal contained in the nilradical vanishes. This is the
zero-ideal case of the uniqueness statement in Stacks 04PT. -/
theorem pureIdeal_eq_bot_of_le_nilradical {R : Type*} [CommRing R]
    (I : Ideal R) [I.Pure] (h : I ≤ nilradical R) : I = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Ideal.exists_eq_mul_of_pure hx
  have hu : IsUnit (1 - y) := (show IsNilpotent y from h hy).isUnit_one_sub
  change x = 0
  apply hu.mul_left_eq_zero.mp
  rw [mul_sub, mul_one, ← hxy, sub_self]

/-- A flat surjection with dense image on prime spectra is an isomorphism.
Surjectivity on spectra is more than this argument requires. -/
theorem flatSurjection_bijective_of_denseSpec {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (hf : f.Flat)
    (hs : Function.Surjective f) (hd : DenseRange (PrimeSpectrum.comap f)) :
    Function.Bijective f := by
  haveI := pure_kernel_of_flat_surjective f hf hs
  refine ⟨(RingHom.injective_iff_ker_eq_bot f).mpr ?_, hs⟩
  exact pureIdeal_eq_bot_of_le_nilradical (RingHom.ker f)
    ((PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mp hd)

end Ladic
