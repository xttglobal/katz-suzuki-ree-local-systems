/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.UnitGaussCharacteristicTwoWittGauge
import Ladic.DiscreteValuationPowerNormalization
import Suzuki.SecondWittChart
import Suzuki.SecondDiscrete
import Suzuki.WittAlgebraTranslation
import Suzuki.WittDeck

/-! On the bounded chart over the second R,Z field of the paper, every
exact Suzuki centre has its full polynomial Witt phase isomorphic to the
constant-label quadratic model. Convergence uses the original valuation
and the unit Gauss completion. The cover comparison retains the original
constant Witt deck labels, uniformly for all n >= 1. This does not
identify a nearby-cycle or Fourier cohomology object. -/
noncomputable section
namespace Suzuki
open Polynomial
set_option autoImplicit false

def originalSuzukiSecondRealValuation (n : ℕ) :
    Valuation (SecondExtension GeometricConstants n) NNReal :=
  Ladic.discreteRealValuation (secondValuation GeometricConstants n)

abbrev originalSuzukiBoundedChartRing (n : ℕ) :=
  Ladic.unitGaussCompletion (originalSuzukiSecondRealValuation n)

def originalSuzukiBoundedChartEmbedding (n : ℕ) :
    (SecondExtension GeometricConstants n)[X] →+* originalSuzukiBoundedChartRing n :=
  Ladic.polynomialUnitGaussEmbedding (originalSuzukiSecondRealValuation n)

def originalSuzukiCompletedPhase (n : ℕ) (a : FirstExtension GeometricConstants n) :
    W₂ (originalSuzukiBoundedChartRing n) :=
  W₂.map (originalSuzukiBoundedChartEmbedding n)
    (wittChartPhase n (secondS GeometricConstants n)
      (algebraMap (FirstExtension GeometricConstants n) (SecondExtension GeometricConstants n) a))

def originalSuzukiCompletedQuadraticPhase (n : ℕ) (z : (SuzukiField n)ˣ) :
    W₂ (originalSuzukiBoundedChartRing n) :=
  W₂.map (originalSuzukiBoundedChartEmbedding n)
    (Q n (C (secondConstants GeometricConstants n (geometricFiniteEmbedding n) z ^ (e n - 1)) * X))

theorem originalSuzukiCompletedChart_coboundary (n : ℕ) (hn : 1 ≤ n)
    (a : FirstExtension GeometricConstants n)
    (ha : (centerPolynomial n (algebraMap GeometricLocalField
      (FirstExtension GeometricConstants n) (localS GeometricConstants))).IsRoot a) :
    ∃ z : (SuzukiField n)ˣ, ∃ b : W₂ (originalSuzukiBoundedChartRing n),
      originalSuzukiCompletedPhase n a =
        originalSuzukiCompletedQuadraticPhase n z + W₂.artinSchreier b := by
  obtain ⟨z, b, E, hE, hid⟩ :=
    geometric_second_center_wittChart_positive_error n hn a ha
  have hsmall : ∀ i : Fin 2, ∀ j : ℕ,
      originalSuzukiSecondRealValuation n ((E.coeff i).coeff j) < 1 := by
    intro i j
    exact (Ladic.discreteRealValuation_strict
      (secondValuation GeometricConstants n) _).mpr (hE i j)
  obtain ⟨g, hg⟩ := Ladic.unitGaussWittPositiveError_coboundary
    (originalSuzukiSecondRealValuation n) E hsmall
  refine ⟨z, W₂.map (originalSuzukiBoundedChartEmbedding n) b + g, ?_⟩
  have hh := congrArg (W₂.map (originalSuzukiBoundedChartEmbedding n)) hid
  change originalSuzukiCompletedPhase n a = _ at hh
  rw [map_add, map_add, W₂.map_artinSchreier] at hh
  rw [hh, map_add, hg]
  dsimp only [originalSuzukiCompletedQuadraticPhase, originalSuzukiBoundedChartEmbedding]
  abel

theorem wittCoboundaryForward_deck {A : Type*}
    [CommRing A] [Nontrivial A] [CharP A 2]
    (f g b : W₂ A) (hfg : f = g + W₂.artinSchreier b) (d : W₂ (ZMod 2)) :
    (wittCoboundaryForward f g b hfg).comp (wittDeckMap f d) =
      (wittDeckMap g d).comp (wittCoboundaryForward f g b hfg) := by
  apply wittAlgebra_hom_ext_universal f
  change W₂.map ((wittCoboundaryForward f g b hfg).toRingHom.comp
    (wittDeckMap f d).toRingHom) (wittUniversal f) =
      W₂.map ((wittDeckMap g d).toRingHom.comp
        (wittCoboundaryForward f g b hfg).toRingHom) (wittUniversal f)
  rw [← W₂.map_comp, ← W₂.map_comp]
  simp only [wittDeckMap_universal, map_add, wittCoboundaryForward_universal,
    W₂.map_algebraMap]
  abel

theorem originalSuzukiCompletedChart_deckEquivariant_cover (n : ℕ) (hn : 1 ≤ n)
    (a : FirstExtension GeometricConstants n)
    (ha : (centerPolynomial n (algebraMap GeometricLocalField
      (FirstExtension GeometricConstants n) (localS GeometricConstants))).IsRoot a) :
    ∃ z : (SuzukiField n)ˣ,
      ∃ e : WittAlgebra (originalSuzukiCompletedPhase n a) ≃ₐ[originalSuzukiBoundedChartRing n]
        WittAlgebra (originalSuzukiCompletedQuadraticPhase n z),
        ∀ d : W₂ (ZMod 2),
          e.toAlgHom.comp (wittDeckMap (originalSuzukiCompletedPhase n a) d) =
            (wittDeckMap (originalSuzukiCompletedQuadraticPhase n z) d).comp e.toAlgHom := by
  obtain ⟨z, b, hb⟩ := originalSuzukiCompletedChart_coboundary n hn a ha
  exact ⟨z, wittCoboundaryEquiv _ _ b hb,
    fun d => wittCoboundaryForward_deck _ _ b hb d⟩

end Suzuki
