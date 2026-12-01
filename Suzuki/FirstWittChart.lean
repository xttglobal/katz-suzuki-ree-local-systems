/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittChartLabel
import Suzuki.FirstExactScalar

/-! The nonconstant polynomial Witt chart about every exact center in the
first field has the stated residue-label quadratic phase, modulo a
polynomial AS-Witt coboundary and an explicit positive error.
-/

namespace Suzuki

open Polynomial

variable (k : Type*) [Field k] [CharP k 2] [IsAlgClosed k] (n : ℕ) (c : SuzukiField n →+* k)

local notation "s₁" => algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)

theorem firstClusterCenter_wittChart_positive_error (hn : 1 ≤ n) (z : (SuzukiField n)ˣ)
    (t : {t : SuzukiField n // V n t = 0}) :
    ∃ b E : W₂ ((FirstExtension k n)[X]),
      (∀ i : Fin 2, ∀ j : ℕ, firstValuation k n ((E.coeff i).coeff j) < 1) ∧
      wittChartPhase n s₁ (firstClusterCenter k n hn c z t) =
        W₂.map C (localPhase n s₁ (firstClusterCenter k n hn c z t)) +
          Q n (C (firstConstants k n c z ^ (e n - 1)) * X) + E + W₂.artinSchreier b :=
  wittChart_label_positive_error (firstValuation k n) hn s₁ (firstClusterCenter k n hn c z t)
    (firstConstants k n c z) (firstValuation_s_gt_one k n)
    (firstClusterCenter_unit k n hn c z t).le (firstValuation_constants k n c z z.ne_zero)
    (firstClusterCenter_distance_sq k n hn c z t) (firstClusterCenter_isRoot k n hn c z t)

theorem first_center_wittChart_positive_error (hn : 1 ≤ n) (a : FirstExtension k n)
    (ha : (centerPolynomial n s₁).IsRoot a) :
    ∃ z : (SuzukiField n)ˣ, ∃ b E : W₂ ((FirstExtension k n)[X]),
      (∀ i : Fin 2, ∀ j : ℕ, firstValuation k n ((E.coeff i).coeff j) < 1) ∧
      wittChartPhase n s₁ a = W₂.map C (localPhase n s₁ a) +
        Q n (C (firstConstants k n c z ^ (e n - 1)) * X) + E + W₂.artinSchreier b := by
  obtain ⟨⟨z, t⟩, rfl⟩ := first_center_roots_exhausted k n hn c a ha
  exact ⟨z, firstClusterCenter_wittChart_positive_error k n c hn z t⟩

theorem geometric_first_center_wittChart_positive_error (n : ℕ) (hn : 1 ≤ n)
    (a : FirstExtension GeometricConstants n)
    (ha : (centerPolynomial n (algebraMap (LaurentSeries GeometricConstants)
      (FirstExtension GeometricConstants n) (localS GeometricConstants))).IsRoot a) :
    ∃ z : (SuzukiField n)ˣ, ∃ b E : W₂ ((FirstExtension GeometricConstants n)[X]),
      (∀ i : Fin 2, ∀ j : ℕ, firstValuation GeometricConstants n ((E.coeff i).coeff j) < 1) ∧
      wittChartPhase n (algebraMap (LaurentSeries GeometricConstants)
        (FirstExtension GeometricConstants n) (localS GeometricConstants)) a =
          W₂.map C (localPhase n (algebraMap (LaurentSeries GeometricConstants)
            (FirstExtension GeometricConstants n) (localS GeometricConstants)) a) +
              Q n (C (firstConstants GeometricConstants n (geometricFiniteEmbedding n) z ^ (e n - 1)) * X) +
                E + W₂.artinSchreier b :=
  first_center_wittChart_positive_error GeometricConstants n (geometricFiniteEmbedding n) hn a ha

end Suzuki
