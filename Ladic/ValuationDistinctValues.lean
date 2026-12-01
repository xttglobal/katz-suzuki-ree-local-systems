/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ValuationPowerIndependence
public import Mathlib.RingTheory.Valuation.IsTrivialOn

@[expose] public section

namespace Ladic

variable {B K Γ J : Type*} [Field B] [Field K] [Algebra B K]
  [LinearOrderedCommGroupWithZero Γ] [Fintype J]

/-- Distinct nonzero values give independence over a trivially valued field. -/
theorem valuation_distinct_values_linearIndependent (v : Valuation K Γ)
    [v.IsTrivialOn B] (w : J → K) (hw : ∀ i, w i ≠ 0)
    (hinj : Function.Injective (fun i => v (w i))) : LinearIndependent B w := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro f hsum i
  by_contra hi
  let t (j : J) : K := algebraMap B K (f j) * w j
  have ht (j : J) (hj : f j ≠ 0) : v (t j) = v (w j) := by
    dsimp [t]
    rw [map_mul, Valuation.IsTrivialOn.eq_one (f j) hj, one_mul]
  have ht0 (j : J) (hj : f j ≠ 0) : t j ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr hj) (hw j)
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => v (t j))
    ⟨i, Finset.mem_univ _⟩
  have hjpos : 0 < v (t j) :=
    (v.pos_iff.mpr (ht0 i hi)).trans_le (hmax i (Finset.mem_univ _))
  have hfj : f j ≠ 0 := by intro hh; simp [t, hh] at hjpos
  have hv : v (∑ l, t l) = v (t j) := by
    apply v.map_sum_eq_of_lt hj
    intro l hl
    have hlj : l ≠ j := by simpa using (Finset.mem_sdiff.mp hl).2
    by_cases hfl : f l = 0
    · simpa [t, hfl] using hjpos
    · refine lt_of_le_of_ne (hmax l (Finset.mem_univ _)) ?_
      intro hh
      rw [ht l hfl, ht j hfj] at hh
      exact hlj (hinj hh)
  simp only [Algebra.smul_def] at hsum
  change ∑ j, t j = 0 at hsum
  rw [hsum, map_zero] at hv
  exact (ne_of_gt hjpos) hv.symm

end Ladic
