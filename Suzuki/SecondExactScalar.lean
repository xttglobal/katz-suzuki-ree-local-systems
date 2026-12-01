/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstExactScalar
import Suzuki.SecondApproximateScalar

/-! Every exact stationary scalar is a Witt coboundary after base change
to the constructed second extension. The assertion ranges over all roots
of the original center polynomial.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] [IsAlgClosed k] (n : ℕ) (c : SuzukiField n →+* k)

local notation "s₁" => algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)

theorem second_bounded_recenter_phase_class_zero (hn : 1 ≤ n) (z : SuzukiField n) (hz : z ≠ 0)
    (a : FirstExtension k n)
    (ha : firstValuation k n (s₁ * (a - firstApproximateCenter k n c z)) ≤ 1) :
    W₂.classMap (localPhase n (secondS k n)
      (algebraMap (FirstExtension k n) (SecondExtension k n) a)) = 0 := by
  have hh := congrArg (W₂.mapClass (algebraMap (FirstExtension k n) (SecondExtension k n)))
    (first_phase_bounded_recenter k n c hn z hz a ha)
  simp only [W₂.mapClass_classMap, map_localPhase] at hh
  change W₂.classMap (localPhase n (secondS k n)
    (algebraMap (FirstExtension k n) (SecondExtension k n) a)) =
      W₂.classMap (localPhase n (secondS k n)
        (algebraMap (FirstExtension k n) (SecondExtension k n) (firstApproximateCenter k n c z))) at hh
  exact hh.trans (second_approximate_phase_class_zero k n c hn z hz)

theorem secondClusterCenter_phase_class_zero (hn : 1 ≤ n) (z : (SuzukiField n)ˣ)
    (t : {t : SuzukiField n // V n t = 0}) :
    W₂.classMap (localPhase n (secondS k n)
      (algebraMap (FirstExtension k n) (SecondExtension k n) (firstClusterCenter k n hn c z t))) = 0 :=
  second_bounded_recenter_phase_class_zero k n c hn z z.ne_zero _ (firstClusterCenter_correction k n hn c z t)

include c in
theorem second_center_phase_class_zero (hn : 1 ≤ n) (a : FirstExtension k n)
    (ha : (centerPolynomial n s₁).IsRoot a) :
    W₂.classMap (localPhase n (secondS k n)
      (algebraMap (FirstExtension k n) (SecondExtension k n) a)) = 0 := by
  obtain ⟨⟨z, t⟩, rfl⟩ := first_center_roots_exhausted k n hn c a ha
  exact secondClusterCenter_phase_class_zero k n c hn z t

include c in
theorem second_center_phase_coboundary (hn : 1 ≤ n) (a : FirstExtension k n)
    (ha : (centerPolynomial n s₁).IsRoot a) :
    ∃ b : W₂ (SecondExtension k n), W₂.artinSchreier b =
      localPhase n (secondS k n) (algebraMap (FirstExtension k n) (SecondExtension k n) a) := by
  exact (QuotientAddGroup.eq_zero_iff (N := (W₂.artinSchreier (k := SecondExtension k n)).range) _).mp
    (second_center_phase_class_zero k n c hn a ha)

theorem geometric_second_center_phase_coboundary (n : ℕ) (hn : 1 ≤ n)
    (a : FirstExtension GeometricConstants n)
    (ha : (centerPolynomial n (algebraMap (LaurentSeries GeometricConstants)
      (FirstExtension GeometricConstants n) (localS GeometricConstants))).IsRoot a) :
    ∃ b : W₂ (SecondExtension GeometricConstants n), W₂.artinSchreier b =
      localPhase n (secondS GeometricConstants n)
        (algebraMap (FirstExtension GeometricConstants n) (SecondExtension GeometricConstants n) a) :=
  second_center_phase_coboundary GeometricConstants n (geometricFiniteEmbedding n) hn a ha

end Suzuki
