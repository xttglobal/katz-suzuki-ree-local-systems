/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstStationaryPhase
import Suzuki.WittSecondClass
import Suzuki.FirstCentralCharacter
import Suzuki.ExactStationaryAlgebra

/-! The complete stationary scalar at every exact center is the central
Artin–Schreier character indexed by its nonzero cluster label.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] [IsAlgClosed k] (n : ℕ) (c : SuzukiField n →+* k)

local notation "s₁" => algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)

theorem first_phase_bounded_recenter (hn : 1 ≤ n) (z : SuzukiField n) (hz : z ≠ 0)
    (a : FirstExtension k n)
    (ha : firstValuation k n (s₁ * (a - firstApproximateCenter k n c z)) ≤ 1) :
    W₂.classMap (localPhase n s₁ a) =
      W₂.classMap (localPhase n s₁ (firstApproximateCenter k n c z)) := by
  have he : a = firstApproximateCenter k n c z +
      (s₁ * (a - firstApproximateCenter k n c z)) / s₁ := by
    rw [mul_div_cancel_left₀ _ (first_s_ne_zero k n)]
    ring
  conv_lhs => rw [he]
  exact first_phase_bounded_shift k n hn s₁ (firstApproximateCenter k n c z)
    (s₁ * (a - firstApproximateCenter k n c z)) (firstValuation_s_gt_one k n)
    (firstValuation_approximate_center_unit k n hn c z hz).le ha
    (first_center_approximate_integral k n hn c z hz)

theorem first_bounded_recenter_phase_class (hn : 1 ≤ n) (z : SuzukiField n) (hz : z ≠ 0)
    (a : FirstExtension k n)
    (ha : firstValuation k n (s₁ * (a - firstApproximateCenter k n c z)) ≤ 1) :
    W₂.classMap (localPhase n s₁ a) =
      W₂.secondClass (firstConstants k n c z * firstR k n ^ h n * s₁) := by
  rw [first_phase_bounded_recenter k n c hn z hz a ha]
  exact first_approximate_phase_class k n c hn z hz

theorem firstExactCenter_phase_class (hn : 1 ≤ n) (z : SuzukiField n) (hz : z ≠ 0) :
    W₂.classMap (localPhase n s₁ (firstExactCenter k n hn c z hz)) =
      W₂.secondClass (firstConstants k n c z * firstR k n ^ h n * s₁) :=
  first_bounded_recenter_phase_class k n c hn z hz _ (firstExactCenter_correction k n hn c z hz)

theorem firstClusterCenter_phase_class (hn : 1 ≤ n) (z : (SuzukiField n)ˣ)
    (t : {t : SuzukiField n // V n t = 0}) :
    W₂.classMap (localPhase n s₁ (firstClusterCenter k n hn c z t)) =
      W₂.secondClass (firstConstants k n c z * firstR k n ^ h n * s₁) :=
  first_bounded_recenter_phase_class k n c hn z z.ne_zero _ (firstClusterCenter_correction k n hn c z t)

theorem first_center_phase_class (hn : 1 ≤ n) (a : FirstExtension k n)
    (ha : (centerPolynomial n s₁).IsRoot a) :
    ∃ z : (SuzukiField n)ˣ, W₂.classMap (localPhase n s₁ a) =
      W₂.secondClass (firstConstants k n c z * firstR k n ^ h n * s₁) := by
  obtain ⟨⟨z, t⟩, rfl⟩ := first_center_roots_exhausted k n hn c a ha
  exact ⟨z, firstClusterCenter_phase_class k n c hn z t⟩

include c in
theorem first_center_phase_class_ne_zero (hn : 1 ≤ n) (a : FirstExtension k n)
    (ha : (centerPolynomial n s₁).IsRoot a) :
    W₂.classMap (localPhase n s₁ a) ≠ 0 := by
  obtain ⟨z, hz⟩ := first_center_phase_class k n c hn a ha
  rw [hz]
  intro hh
  obtain ⟨b, hb⟩ := (W₂.secondClass_eq_zero_iff _).mp hh
  apply first_central_character_nontrivial k n c z z.ne_zero
  exact ⟨b, by simpa only [mul_assoc] using hb⟩

theorem geometric_first_center_phase_class (n : ℕ) (hn : 1 ≤ n)
    (a : FirstExtension GeometricConstants n)
    (ha : (centerPolynomial n (algebraMap (LaurentSeries GeometricConstants)
      (FirstExtension GeometricConstants n) (localS GeometricConstants))).IsRoot a) :
    ∃ z : (SuzukiField n)ˣ, W₂.classMap (localPhase n
      (algebraMap (LaurentSeries GeometricConstants) (FirstExtension GeometricConstants n)
        (localS GeometricConstants)) a) =
      W₂.secondClass (firstConstants GeometricConstants n (geometricFiniteEmbedding n) z *
        firstR GeometricConstants n ^ h n *
          algebraMap (LaurentSeries GeometricConstants) (FirstExtension GeometricConstants n)
            (localS GeometricConstants)) :=
  first_center_phase_class GeometricConstants n (geometricFiniteEmbedding n) hn a ha

theorem geometric_first_center_phase_class_ne_zero (n : ℕ) (hn : 1 ≤ n)
    (a : FirstExtension GeometricConstants n)
    (ha : (centerPolynomial n (algebraMap (LaurentSeries GeometricConstants)
      (FirstExtension GeometricConstants n) (localS GeometricConstants))).IsRoot a) :
    W₂.classMap (localPhase n
      (algebraMap (LaurentSeries GeometricConstants) (FirstExtension GeometricConstants n)
        (localS GeometricConstants)) a) ≠ 0 :=
  first_center_phase_class_ne_zero GeometricConstants n (geometricFiniteEmbedding n) hn a ha

end Suzuki
