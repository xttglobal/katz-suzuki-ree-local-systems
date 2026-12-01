/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.DvrIdealQuotientLength

/-! Exact arithmetic of nonzero ideal quotient lengths in a DVR. -/
@[expose] public noncomputable section
namespace Ladic
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem dvr_ideal_quotient_length_nat (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ n : ℕ, I = IsLocalRing.maximalIdeal R ^ n ∧ Module.length R (R ⧸ I) = n := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hπ
  have hp : I = IsLocalRing.maximalIdeal R ^ n := by
    rw [hn, hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
  exact ⟨n, hp, hp ▸ IsDiscreteValuationRing.length_quotient_pow_maximalIdeal R n⟩

theorem dvr_ideal_quotient_length_ne_top (I : Ideal R) (hI : I ≠ ⊥) :
    Module.length R (R ⧸ I) ≠ ⊤ := by
  obtain ⟨n, _, hn⟩ := dvr_ideal_quotient_length_nat I hI
  rw [hn]
  exact ENat.coe_ne_top n

theorem dvr_ideal_product_quotient_length (I J : Ideal R) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    Module.length R (R ⧸ I * J) = Module.length R (R ⧸ I) + Module.length R (R ⧸ J) := by
  obtain ⟨a, ha, hla⟩ := dvr_ideal_quotient_length_nat I hI
  obtain ⟨b, hb, hlb⟩ := dvr_ideal_quotient_length_nat J hJ
  rw [ha, hb, ← pow_add, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, Nat.cast_add]

end Ladic
