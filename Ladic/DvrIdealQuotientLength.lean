/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-! Quotient length identifies an ideal in a DVR, including the zero ideal.
Ring isomorphisms preserve quotient length without a choice of uniformizer. -/

@[expose] public noncomputable section
namespace Ladic

theorem ringEquiv_ideal_quotient_length {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) :
    Module.length S (S ⧸ I.map e) = Module.length R (R ⧸ I) := by
  rw [Module.length_quotient, Module.length_quotient]
  exact Order.coheight_orderIso e.idealComapOrderIso.symm I

theorem dvr_ideal_quotient_length {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (I : Ideal R) :
    Module.length R (R ⧸ I) = (IsDiscreteValuationRing.idealOrderIsoENat R I).ofDual := by
  rw [Module.length_quotient]
  have h := (Order.coheight_orderIso (IsDiscreteValuationRing.idealOrderIsoENat R) I).symm
  change Order.coheight I =
    Order.coheight (OrderDual.toDual
      (IsDiscreteValuationRing.idealOrderIsoENat R I).ofDual) at h
  simpa only [Order.coheight_toDual, Order.height_enat] using h

theorem dvr_ideal_eq_iff_quotient_length_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (I J : Ideal R) :
    I = J ↔ Module.length R (R ⧸ I) = Module.length R (R ⧸ J) := by
  constructor
  · rintro rfl
    rfl
  · intro h
    rw [dvr_ideal_quotient_length, dvr_ideal_quotient_length] at h
    exact (IsDiscreteValuationRing.idealOrderIsoENat R).injective h

theorem dvr_ideal_eq_pow_of_quotient_length {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (I : Ideal R) (n : ℕ)
    (h : Module.length R (R ⧸ I) = n) : I = IsLocalRing.maximalIdeal R ^ n := by
  apply (dvr_ideal_eq_iff_quotient_length_eq I _).mpr
  rw [IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, h]

end Ladic
