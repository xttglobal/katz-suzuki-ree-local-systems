/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentCoordinateStability
public import Ladic.ContinuousValuationEquivalence

@[expose] public section

namespace Ree.LaurentTower

open CoordinateChange
open scoped WithZero

/-- Every automorphism over the Laurent base preserves the intrinsic
valuation. Continuity follows from finite dimension, and the fixed base
parameter fixes the scale on the cyclic value group. -/
theorem automorphism_preserves_valuation (n : ℕ)
    (σ : Extension n ≃ₐ[Base n] Extension n) (x : Extension n) :
    valuation n (σ x) = valuation n x := by
  letI : (Valued.v : Valuation (Base n) ℤᵐ⁰).RankOne := base_rankOne n
  letI := Valued.toNontriviallyNormedField (Base n) ℤᵐ⁰
  have he : (valuation n).IsEquiv ((valuation n).comap σ.toRingEquiv.toRingHom) :=
    Ladic.continuous_ringEquiv_valuation_isEquiv σ.toRingEquiv
      σ.toLinearMap.continuous_of_finiteDimensional
      σ.symm.toLinearMap.continuous_of_finiteDimensional
  have hd : q n ^ 3 * (q n - 1) ≠ 0 :=
    (Nat.mul_pos (pow_pos (q_pos n) _) (Nat.sub_pos_of_lt (q_gt_one n))).ne'
  have hp : valuation n (σ (fullPole n)) = valuation n (fullPole n) := by
    have ht : valuation n ((fullPole n) ^ (q n ^ 3 * (q n - 1))) =
        valuation n (algebraMap (Base n) (Extension n) (quotient n)) := by
      rw [map_pow, fullPole_value_power]
    have hh := he.eq_iff.mp ht
    change valuation n (σ ((fullPole n) ^ (q n ^ 3 * (q n - 1)))) =
      valuation n (σ (algebraMap (Base n) (Extension n) (quotient n))) at hh
    rw [map_pow, map_pow, σ.commutes] at hh
    exact (pow_left_inj₀ zero_le zero_le hd).mp (hh.trans (fullPole_value_power n).symm)
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨k, hk⟩ := valuation_exists_fullPole_zpow n x hx
  have ht : valuation n x = valuation n (fullPole n ^ k) := by rw [map_zpow₀]; exact hk
  have hh := he.eq_iff.mp ht
  change valuation n (σ x) = valuation n (σ (fullPole n ^ k)) at hh
  rw [map_zpow₀, map_zpow₀, hp] at hh
  exact hh.trans hk.symm

/-- The corrected coordinates retain any wild coordinate law of a base
automorphism. Isometry and fixation of the corrected pole are proved. -/
theorem corrected_wild_action (n : ℕ) (E : Base n) (hE : baseValuation n E ≤ 1)
    (u : Extension n)
    (hu : u ^ (q n - 1) = 1 + algebraMap (Base n) (Extension n) E / pole n ^ (q n - 1))
    (hnear : valuation n (u - 1) < 1)
    (y : Coordinates (Extension n)) (hy : IsSolution n (pole n * u) y)
    (hc : Close (valuation n) y (coordinates n))
    (σ : Extension n ≃ₐ[Base n] Extension n) (A B C : Extension n)
    (hA : A ^ q n = A) (hB : B ^ q n = B) (hC : C ^ q n = C)
    (hσ : map σ.toRingEquiv.toRingHom (coordinates n) = wild n A B C (coordinates n)) :
    map σ.toRingEquiv.toRingHom y = wild n A B C y := by
  have hm := map_solution n (pole n) (coordinates n) σ.toRingEquiv.toRingHom (equations n)
  rw [hσ] at hm
  have hw := wild_solution n (pole n) A B C (coordinates n) hA hB hC (equations n)
  have hS : σ (pole n) = pole n := hm.1.symm.trans hw.1
  have hS' : σ (pole n * u) = pole n * u := by
    have hh := quotient_root_weight (valuation n) n (pole n)
      (algebraMap (Base n) (Extension n) E) u 1 (pole_value n).1 (bounded_base_value n E hE)
      hu hnear σ.toRingEquiv.toRingHom (automorphism_preserves_valuation n σ)
      (by change σ (pole n) = 1 * pole n; rw [one_mul]; exact hS)
      (by rw [quotient_equation]; exact σ.commutes _) (σ.commutes E)
    change σ (pole n * u) = 1 * (pole n * u) at hh
    simpa only [one_mul] using hh
  exact wild_equivariant (valuation n) n (pole n * u) A B C σ.toRingEquiv.toRingHom
    (automorphism_preserves_valuation n σ) hS' hA hB hC (coordinates n) y hy hc hσ

/-- The corrected coordinates retain the tame weights of every base
automorphism satisfying the original tame coordinate law. -/
theorem corrected_tame_action (n : ℕ) (E : Base n) (hE : baseValuation n E ≤ 1)
    (u : Extension n)
    (hu : u ^ (q n - 1) = 1 + algebraMap (Base n) (Extension n) E / pole n ^ (q n - 1))
    (hnear : valuation n (u - 1) < 1)
    (y : Coordinates (Extension n)) (hy : IsSolution n (pole n * u) y)
    (hc : Close (valuation n) y (coordinates n))
    (σ : Extension n ≃ₐ[Base n] Extension n) (η : Extension n) (hη : η ^ q n = η)
    (hσ : map σ.toRingEquiv.toRingHom (coordinates n) = tame n η (coordinates n)) :
    map σ.toRingEquiv.toRingHom y = tame n η y := by
  have hm := map_solution n (pole n) (coordinates n) σ.toRingEquiv.toRingHom (equations n)
  rw [hσ] at hm
  have ht := tame_solution n (pole n) η (coordinates n) hη (equations n)
  have hS : σ (pole n) = η * pole n := hm.1.symm.trans ht.1
  have hS' : σ (pole n * u) = η * (pole n * u) :=
    quotient_root_weight (valuation n) n (pole n)
      (algebraMap (Base n) (Extension n) E) u η (pole_value n).1 (bounded_base_value n E hE)
      hu hnear σ.toRingEquiv.toRingHom (automorphism_preserves_valuation n σ) hS
      (by rw [quotient_equation]; exact σ.commutes _) (σ.commutes E)
  exact tame_equivariant (valuation n) n (pole n * u) η σ.toRingEquiv.toRingHom
    (automorphism_preserves_valuation n σ) hS' hη (coordinates n) y hy hc hσ

end Ree.LaurentTower
