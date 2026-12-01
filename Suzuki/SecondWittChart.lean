/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstWittChart
import Suzuki.SecondExactScalar
import Suzuki.SecondValuation
import Suzuki.WittChartBaseChange

/-! Over the second field, every exact-center polynomial chart is the
residue-label quadratic phase plus an AS-Witt coboundary and an error
whose every Witt-coordinate coefficient has positive valuation.
-/

namespace Suzuki

open Polynomial

variable (k : Type*) [Field k] [CharP k 2] [IsAlgClosed k] (n : ℕ) (c : SuzukiField n →+* k)

local notation "s₁" => algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)

theorem second_center_wittChart_positive_error (hn : 1 ≤ n) (a : FirstExtension k n)
    (ha : (centerPolynomial n s₁).IsRoot a) :
    ∃ z : (SuzukiField n)ˣ, ∃ b E : W₂ ((SecondExtension k n)[X]),
      (∀ i : Fin 2, ∀ j : ℕ, secondValuation k n ((E.coeff i).coeff j) < 1) ∧
      wittChartPhase n (secondS k n) (algebraMap (FirstExtension k n) (SecondExtension k n) a) =
        Q n (C (secondConstants k n c z ^ (e n - 1)) * X) + E + W₂.artinSchreier b := by
  let ρ := algebraMap (FirstExtension k n) (SecondExtension k n)
  let Φ := Polynomial.mapRingHom ρ
  obtain ⟨z, b, E, hE, hid⟩ := first_center_wittChart_positive_error k n c hn a ha
  obtain ⟨b₀, hb₀⟩ := second_center_phase_coboundary k n c hn a ha
  have hh := congrArg (W₂.map Φ) hid
  dsimp only [Φ] at hh
  simp only [map_add, map_wittChartPhase, map_wittPolynomial_constant, map_Q, map_localPhase,
    W₂.map_artinSchreier, Polynomial.coe_mapRingHom, Polynomial.map_mul, map_C, map_X, map_pow ρ] at hh
  change wittChartPhase n (secondS k n) (ρ a) =
    W₂.map C (localPhase n (secondS k n) (ρ a)) +
      Q n (C (secondConstants k n c z ^ (e n - 1)) * X) + W₂.map Φ E +
        W₂.artinSchreier (W₂.map Φ b) at hh
  have hE' : ∀ i : Fin 2, ∀ j : ℕ,
      secondValuation k n (((W₂.map Φ E).coeff i).coeff j) < 1 := by
    intro i j
    rw [map_wittPolynomial_coeff]
    have hx := (Valuation.HasExtension.val_map_lt_iff (firstValuation k n) (secondValuation k n)
      ((E.coeff i).coeff j) 1).mpr (by simpa only [map_one] using hE i j)
    simpa only [map_one] using hx
  refine ⟨z, W₂.map Φ b + W₂.map C b₀, W₂.map Φ E, hE', ?_⟩
  rw [hh, ← hb₀, W₂.map_artinSchreier, map_add]
  abel

theorem geometric_second_center_wittChart_positive_error (n : ℕ) (hn : 1 ≤ n)
    (a : FirstExtension GeometricConstants n)
    (ha : (centerPolynomial n (algebraMap (LaurentSeries GeometricConstants)
      (FirstExtension GeometricConstants n) (localS GeometricConstants))).IsRoot a) :
    ∃ z : (SuzukiField n)ˣ, ∃ b E : W₂ ((SecondExtension GeometricConstants n)[X]),
      (∀ i : Fin 2, ∀ j : ℕ, secondValuation GeometricConstants n ((E.coeff i).coeff j) < 1) ∧
      wittChartPhase n (secondS GeometricConstants n)
        (algebraMap (FirstExtension GeometricConstants n) (SecondExtension GeometricConstants n) a) =
          Q n (C (secondConstants GeometricConstants n (geometricFiniteEmbedding n) z ^ (e n - 1)) * X) +
            E + W₂.artinSchreier b :=
  second_center_wittChart_positive_error GeometricConstants n (geometricFiniteEmbedding n) hn a ha

end Suzuki
