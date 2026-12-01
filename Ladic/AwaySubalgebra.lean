/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Adjoin.Basic

@[expose] public noncomputable section

namespace Ladic

open scoped nonZeroDivisors

variable (R K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (r : R) (hr : r ≠ 0)

/-- Localization away from a nonzero element, embedded in the fraction field. -/
def awaySubalgebra : Subalgebra R K :=
  Localization.subalgebra.ofField K (Submonoid.powers r)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hr))

instance awaySubalgebra_localization : IsLocalization.Away r (awaySubalgebra R K r hr) :=
  inferInstanceAs (IsLocalization.Away r
    (Localization.subalgebra.ofField K (Submonoid.powers r)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hr))))

theorem awaySubalgebra_eq_adjoin_inv :
    awaySubalgebra R K r hr = Algebra.adjoin R {(algebraMap R K r)⁻¹} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨m, rfl⟩ := hs
    rw [map_pow, ← inv_pow]
    exact (Algebra.adjoin R {(algebraMap R K r)⁻¹}).mul_mem
      (Subalgebra.algebraMap_mem _ a)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _)
  · apply Algebra.adjoin_le
    intro x hx
    have hx' : x = (algebraMap R K r)⁻¹ := Set.mem_singleton_iff.mp hx
    subst x
    exact ⟨1, r, Submonoid.mem_powers r, by simp⟩

end Ladic
