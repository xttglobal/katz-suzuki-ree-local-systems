/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGeometricOuterCharts
import SuzukiOuterDiscComparison
import Suzuki.FirstWittChart
import Suzuki.SecondExactScalar

/-! # The Suzuki component phases

For every residue label `z`, the descended Suzuki phase, written in the disc
coordinate `w` of the selected outer disc (`x = c_z + r w`), is an exact
polynomial Witt coboundary away from

`F_z = Q n (a_z w) + E_z`,

where `Q n (a_z w)` is the constant leaf phase (`originalSuzukiConstantQuadraticPhase`)
and every coefficient of `E_z` has valuation `< 1`. No convergent gauge enters:
the identity holds in `W₂(M[w])`, `M = OuterChartField n`.

This is the `F_z` algebra of the per-component Witt model `𝒞_z` (a two-level
Artin–Schreier–Witt cover of `ℙ¹_O` in the coordinate `w`, whose generic fibre
is the outer Suzuki curve and whose closed fibre is the leaf of `z` plus a
unibranch cusp over `w = ∞`). -/
noncomputable section
namespace Suzuki.ComponentModel
open Suzuki Polynomial Ladic
set_option autoImplicit false

variable (n : ℕ) (hn : 1 ≤ n)

local notation "M" => OuterChartField n

/-- The constant leaf phase over `M`. -/
def leafPhase (z : (SuzukiField n)ˣ) : W₂ M[X] :=
  W₂.map (Polynomial.mapRingHom (originalSuzukiSecondConstantEmbedding n))
    (originalSuzukiConstantQuadraticPhase n z)

/-- The descended phase in disc coordinates is the leaf phase plus a small
polynomial error, up to an exact polynomial Witt coboundary. -/
theorem descendedDisc_phase_decomposition (z : (SuzukiField n)ˣ) :
    ∃ E y : W₂ M[X],
      (∀ i : Fin 2, ∀ j : ℕ, originalSuzukiSecondRealValuation n ((E.coeff i).coeff j) < 1) ∧
      W₂.map (descendedChartMap n (secondParameterUnit n)
          (algebraMap _ M (selectedOuterCenter n hn z)))
          (actualDescendedParameterPhase n (secondParameterUnit n ^ D n)) =
        leafPhase n z + E + W₂.artinSchreier y := by
  let t : {t : SuzukiField n // V n t = 0} := ⟨0, V_zero n⟩
  let a := firstClusterCenter GeometricConstants n hn (geometricFiniteEmbedding n) z t
  let ρ := algebraMap (FirstExtension GeometricConstants n) (SecondExtension GeometricConstants n)
  let Φ := Polynomial.mapRingHom ρ
  obtain ⟨b, E, hE, hid⟩ := firstClusterCenter_wittChart_positive_error
    GeometricConstants n (geometricFiniteEmbedding n) hn z t
  obtain ⟨b₀, hb₀⟩ := geometric_second_center_phase_coboundary n hn a
    (firstClusterCenter_isRoot GeometricConstants n hn (geometricFiniteEmbedding n) z t)
  have hh := congrArg (W₂.map Φ) hid
  dsimp only [Φ] at hh
  simp only [map_add, map_wittChartPhase, map_wittPolynomial_constant, map_Q, map_localPhase,
    W₂.map_artinSchreier, Polynomial.coe_mapRingHom, Polynomial.map_mul, map_C, map_X, map_pow ρ] at hh
  change wittChartPhase n (secondS GeometricConstants n) (ρ a) =
    W₂.map C (localPhase n (secondS GeometricConstants n) (ρ a)) +
      Q n (C (secondConstants GeometricConstants n (geometricFiniteEmbedding n) z ^ (e n - 1)) * X) +
        W₂.map Φ E + W₂.artinSchreier (W₂.map Φ b) at hh
  have hsmall : ∀ i : Fin 2, ∀ j : ℕ,
      originalSuzukiSecondRealValuation n (((W₂.map Φ E).coeff i).coeff j) < 1 := by
    intro i j
    apply (Ladic.discreteRealValuation_strict (secondValuation GeometricConstants n) _).mpr
    rw [map_wittPolynomial_coeff]
    have hx := (Valuation.HasExtension.val_map_lt_iff
      (firstValuation GeometricConstants n) (secondValuation GeometricConstants n)
        ((E.coeff i).coeff j) 1).mpr (by simpa only [map_one] using hE i j)
    simpa only [map_one] using hx
  have hleaf : leafPhase n z =
      Q n (C (secondConstants GeometricConstants n (geometricFiniteEmbedding n) z ^ (e n - 1)) * X) := by
    unfold leafPhase originalSuzukiConstantQuadraticPhase
    rw [map_Q]
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, ← C_pow]
    rw [map_pow (originalSuzukiSecondConstantEmbedding n)]
    rfl
  refine ⟨W₂.map Φ E, W₂.map Φ b + W₂.map C b₀, hsmall, ?_⟩
  rw [descendedChart_phase]
  change wittChartPhase n (secondS GeometricConstants n) (ρ a) = _
  rw [hh, hleaf, ← hb₀, W₂.map_artinSchreier, map_add]
  abel

end Suzuki.ComponentModel
