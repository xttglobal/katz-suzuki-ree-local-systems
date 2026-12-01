/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianCoverFactors

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- An equality valid on a principal open holds after multiplication
by an idempotent supported in that open. -/
theorem idempotent_mul_eq_of_basicOpen_le (T : Type u) [CommRing T]
    (e t x y : T) (he : IsIdempotentElem e)
    (hopen : PrimeSpectrum.basicOpen e ≤ PrimeSpectrum.basicOpen t)
    (h : t * (x - y) = 0) : e * x = e * y := by
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp
    ((PrimeSpectrum.basicOpen_le_basicOpen_iff e t).mp hopen)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hn
  have hz : e * (x - y) = 0 := by
    calc
      e * (x - y) = e ^ (n + 1) * (x - y) := by rw [he.pow_succ_eq n]
      _ = e * a * (t * (x - y)) := by rw [pow_succ, ha]; ring
      _ = 0 := by rw [h, mul_zero]
  exact sub_eq_zero.mp (by simpa only [mul_sub] using hz)

end Ladic
