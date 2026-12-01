/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstNonlinearScalar
import Suzuki.WittBaseChange
import Suzuki.SecondGalois

/-! The full approximate stationary scalar becomes a Witt coboundary in
the second tower, using its proved central equation.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] [IsAlgClosed k] (n : ℕ) (c : SuzukiField n →+* k)

theorem second_approximate_phase_class_zero (hn : 1 ≤ n) (z : SuzukiField n) (hz : z ≠ 0) :
    W₂.classMap (localPhase n (secondS k n)
      (algebraMap (FirstExtension k n) (SecondExtension k n) (firstApproximateCenter k n c z))) = 0 := by
  have hh := congrArg (W₂.mapClass (algebraMap (FirstExtension k n) (SecondExtension k n)))
    (first_approximate_phase_class k n c hn z hz)
  rw [W₂.mapClass_classMap, map_localPhase, W₂.mapClass_secondClass] at hh
  simp only [map_mul (algebraMap (FirstExtension k n) (SecondExtension k n)),
    map_pow (algebraMap (FirstExtension k n) (SecondExtension k n))] at hh
  change W₂.classMap (localPhase n (secondS k n)
    (algebraMap (FirstExtension k n) (SecondExtension k n) (firstApproximateCenter k n c z))) =
      W₂.secondClass (secondConstants k n c z * secondR k n ^ h n * secondS k n) at hh
  rw [hh]
  exact central_phase_class_zero n (secondConstants k n c z) (secondR k n) (secondZ k n) (secondS k n)
    (secondConstants_pow_q k n c z) (secondZ_equation k n)

theorem second_approximate_phase_coboundary (hn : 1 ≤ n) (z : SuzukiField n) (hz : z ≠ 0) :
    ∃ a : W₂ (SecondExtension k n), W₂.artinSchreier a =
      localPhase n (secondS k n)
        (algebraMap (FirstExtension k n) (SecondExtension k n) (firstApproximateCenter k n c z)) := by
  exact (QuotientAddGroup.eq_zero_iff (N := (W₂.artinSchreier (k := SecondExtension k n)).range) _).mp
    (second_approximate_phase_class_zero k n c hn z hz)

theorem geometric_second_approximate_phase_coboundary (n : ℕ) (hn : 1 ≤ n)
    (z : SuzukiField n) (hz : z ≠ 0) :
    ∃ a : W₂ (SecondExtension GeometricConstants n), W₂.artinSchreier a =
      localPhase n (secondS GeometricConstants n)
        (algebraMap (FirstExtension GeometricConstants n) (SecondExtension GeometricConstants n)
          (firstApproximateCenter GeometricConstants n (geometricFiniteEmbedding n) z)) :=
  second_approximate_phase_coboundary GeometricConstants n (geometricFiniteEmbedding n) hn z hz

end Suzuki
