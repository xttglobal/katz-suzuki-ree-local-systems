/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalOrbitBranchCompletedReciprocalCoordinate
import Ree.ActualRationalInfinityStalkLocalization
import Ladic.DenseUniformRingCompletionEquiv

/-! A ring equivalence from power series to the same original marked
Laurent integer completion. It is induced by the dense infinity stalk
embeddings. Its variable maps to (tau-beta)^(-1), as proved using the
marked stalk pullback. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Topology
open scoped Topology LaurentSeries RatFunc WithZero
set_option autoImplicit false

local instance orbitPowerSeriesInfinityWithIdeal (n : ℕ) :
    WithIdeal ((gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n)) :=
  ⟨IsLocalRing.maximalIdeal _⟩

local instance orbitPowerSeriesPolynomialWithIdeal (n : ℕ) :
    WithIdeal (Ladic.PolynomialZeroStalk (LaurentTower.Constants n)) :=
  ⟨IsLocalRing.maximalIdeal _⟩

private def originalInfinityIntegerRingHom {n : ℕ} (hn : 1 ≤ n) :
    (gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n) →+*
      (LaurentTower.baseValuation n).valuationSubring := by
  let f := (reeFullQuotientGenericLaurentBaseEmbedding n).comp
    ((algebraMap ((gluedBaseScheme n).presheaf.stalk (reeQuotientCurve n (markedPoint n)))
      (gluedBaseScheme n).functionField).comp (originalOrbitMarkedStalkRingEquiv hn).toRingHom)
  exact f.codRestrict (LaurentTower.baseValuation n).valuationSubring.toSubring (fun r => by
    change LaurentTower.baseValuation n (f r) ≤ 1
    have h := originalOrbitInfinityStalkLaurentEmbedding_originalMap hn r
    change (originalOrbitInfinityStalkLaurentEmbedding hn r).val = f r at h
    rw [← h]
    exact (originalOrbitInfinityStalkLaurentEmbedding hn r).property)

private theorem originalInfinityIntegerRingHom_eq {n : ℕ} (hn : 1 ≤ n)
    (r : (gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n)) :
    originalInfinityIntegerRingHom hn r = originalOrbitInfinityStalkLaurentEmbedding hn r :=
  Subtype.ext (originalOrbitInfinityStalkLaurentEmbedding_originalMap hn r).symm

private theorem originalInfinityIntegerRingHom_function {n : ℕ} (hn : 1 ≤ n) :
    (originalInfinityIntegerRingHom hn :
      (gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n) →
        (LaurentTower.baseValuation n).valuationSubring) =
      originalOrbitInfinityStalkLaurentEmbedding hn :=
  funext (originalInfinityIntegerRingHom_eq hn)

private def polynomialIntegerLaurentRingHom (n : ℕ) :
    Ladic.PolynomialZeroStalk (LaurentTower.Constants n) →+*
      (Valued.v : Valuation (LaurentSeries (LaurentTower.Constants n)) ℤᵐ⁰).valuationSubring :=
  ((algebraMap (RatFunc (LaurentTower.Constants n)) (LaurentSeries (LaurentTower.Constants n))).comp
    ((RatFunc.polynomialValuationX (LaurentTower.Constants n)).valuationSubring.subtype.comp
      (Ladic.polynomialZeroStalkIntegerRingEquiv (LaurentTower.Constants n)).toRingHom)).codRestrict
    (Valued.v : Valuation (LaurentSeries (LaurentTower.Constants n)) ℤᵐ⁰).valuationSubring.toSubring
    (fun r => by
      change Valued.v
        (((Ladic.polynomialZeroStalkIntegerRingEquiv (LaurentTower.Constants n) r).val :
          RatFunc (LaurentTower.Constants n)) : LaurentSeries (LaurentTower.Constants n)) ≤ 1
      rw [LaurentSeries.valuation_coe_ratFunc]
      exact (Ladic.polynomialZeroStalkIntegerRingEquiv (LaurentTower.Constants n) r).property)

private theorem polynomialIntegerLaurentRingHom_eq (n : ℕ)
    (r : Ladic.PolynomialZeroStalk (LaurentTower.Constants n)) :
    polynomialIntegerLaurentRingHom n r =
      Ladic.polynomialZeroStalkLaurentEmbedding (LaurentTower.Constants n) r := rfl

private theorem polynomialIntegerLaurentRingHom_function (n : ℕ) :
    (polynomialIntegerLaurentRingHom n :
      Ladic.PolynomialZeroStalk (LaurentTower.Constants n) →
        (Valued.v : Valuation (LaurentSeries (LaurentTower.Constants n)) ℤᵐ⁰).valuationSubring) =
      Ladic.polynomialZeroStalkLaurentEmbedding (LaurentTower.Constants n) :=
  funext (polynomialIntegerLaurentRingHom_eq n)

private def originalInfinityPolynomialUniformEquiv (n : ℕ) :
    (gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n) ≃ᵤ
      Ladic.PolynomialZeroStalk (LaurentTower.Constants n) :=
  Ladic.maximalAdicRingEquivUniform rfl rfl (actualRationalInfinityStalkLocalization n)

def originalOrbitMarkedLaurentIntegerCoordinateEquiv {n : ℕ} (hn : 1 ≤ n) :
    (LaurentTower.baseValuation n).valuationSubring ≃+*
      (Valued.v : Valuation (LaurentSeries (LaurentTower.Constants n)) ℤᵐ⁰).valuationSubring := by
  letI : IsTopologicalRing (LaurentTower.baseValuation n).valuationSubring :=
    (LaurentTower.baseValuation n).valuationSubring.toSubring.instIsTopologicalRing
  letI : IsTopologicalRing
      (Valued.v : Valuation (LaurentSeries (LaurentTower.Constants n)) ℤᵐ⁰).valuationSubring :=
    (Valued.v : Valuation (LaurentSeries (LaurentTower.Constants n)) ℤᵐ⁰).valuationSubring.toSubring.instIsTopologicalRing
  letI : CompleteSpace (LaurentTower.baseValuation n).valuationSubring :=
    (Valued.isClosed_valuationSubring (LaurentTower.Base n)).isComplete.completeSpace_coe
  letI : CompleteSpace
      (Valued.v : Valuation (LaurentSeries (LaurentTower.Constants n)) ℤᵐ⁰).valuationSubring :=
    (Valued.isClosed_valuationSubring (LaurentSeries (LaurentTower.Constants n))).isComplete.completeSpace_coe
  have hf : IsUniformInducing (originalInfinityIntegerRingHom hn) := by
    rw [originalInfinityIntegerRingHom_function]
    exact (originalOrbitInfinityStalkLaurentEmbedding_isUniformEmbedding hn).isUniformInducing
  have hg : IsUniformInducing (polynomialIntegerLaurentRingHom n) := by
    have h : IsUniformInducing (Ladic.polynomialZeroStalkLaurentEmbedding (LaurentTower.Constants n)) :=
      (Ladic.polynomialZeroStalkLaurentCompletion (LaurentTower.Constants n)).isUniformInducing
    rw [polynomialIntegerLaurentRingHom_function]
    exact h
  have hd : DenseRange (originalInfinityIntegerRingHom hn) := by
    rw [originalInfinityIntegerRingHom_function]
    exact originalOrbitInfinityStalkLaurentEmbedding_denseRange hn
  have he : DenseRange (polynomialIntegerLaurentRingHom n) := by
    have h : DenseRange (Ladic.polynomialZeroStalkLaurentEmbedding (LaurentTower.Constants n)) :=
      (Ladic.polynomialZeroStalkLaurentCompletion (LaurentTower.Constants n)).dense
    rw [polynomialIntegerLaurentRingHom_function]
    exact h
  exact Ladic.denseUniformRingCompletionEquiv (originalInfinityIntegerRingHom hn)
    (polynomialIntegerLaurentRingHom n) hf hg hd he (actualRationalInfinityStalkLocalization n)
    (originalInfinityPolynomialUniformEquiv n).uniformContinuous
    (originalInfinityPolynomialUniformEquiv n).symm.uniformContinuous

theorem originalOrbitMarkedLaurentIntegerCoordinateEquiv_source {n : ℕ} (hn : 1 ≤ n)
    (r : (gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n)) :
    originalOrbitMarkedLaurentIntegerCoordinateEquiv hn
      (originalOrbitInfinityStalkLaurentEmbedding hn r) =
        Ladic.polynomialZeroStalkLaurentEmbedding (LaurentTower.Constants n)
          (actualRationalInfinityStalkLocalization n r) := by
  letI : IsTopologicalRing (LaurentTower.baseValuation n).valuationSubring :=
    (LaurentTower.baseValuation n).valuationSubring.toSubring.instIsTopologicalRing
  letI : IsTopologicalRing
      (Valued.v : Valuation (LaurentSeries (LaurentTower.Constants n)) ℤᵐ⁰).valuationSubring :=
    (Valued.v : Valuation (LaurentSeries (LaurentTower.Constants n)) ℤᵐ⁰).valuationSubring.toSubring.instIsTopologicalRing
  letI : CompleteSpace (LaurentTower.baseValuation n).valuationSubring :=
    (Valued.isClosed_valuationSubring (LaurentTower.Base n)).isComplete.completeSpace_coe
  letI : CompleteSpace
      (Valued.v : Valuation (LaurentSeries (LaurentTower.Constants n)) ℤᵐ⁰).valuationSubring :=
    (Valued.isClosed_valuationSubring (LaurentSeries (LaurentTower.Constants n))).isComplete.completeSpace_coe
  rw [← originalInfinityIntegerRingHom_eq, ← polynomialIntegerLaurentRingHom_eq]
  exact Ladic.denseUniformRingCompletionEquiv_source
    (originalInfinityIntegerRingHom hn) (polynomialIntegerLaurentRingHom n)
    (by rw [originalInfinityIntegerRingHom_function];
        exact (originalOrbitInfinityStalkLaurentEmbedding_isUniformEmbedding hn).isUniformInducing)
    (by rw [polynomialIntegerLaurentRingHom_function];
        exact (Ladic.polynomialZeroStalkLaurentCompletion (LaurentTower.Constants n)).isUniformInducing)
    (by rw [originalInfinityIntegerRingHom_function];
        exact originalOrbitInfinityStalkLaurentEmbedding_denseRange hn)
    (by rw [polynomialIntegerLaurentRingHom_function];
        exact (Ladic.polynomialZeroStalkLaurentCompletion (LaurentTower.Constants n)).dense)
    (actualRationalInfinityStalkLocalization n)
    (originalInfinityPolynomialUniformEquiv n).uniformContinuous
    (originalInfinityPolynomialUniformEquiv n).symm.uniformContinuous r

def originalOrbitBranchPowerSeriesRingEquiv {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries (LaurentTower.Constants n) ≃+* (LaurentTower.baseValuation n).valuationSubring :=
  (Ladic.powerSeriesLaurentIntegerRingEquiv (LaurentTower.Constants n)).trans
    (originalOrbitMarkedLaurentIntegerCoordinateEquiv hn).symm

theorem originalOrbitBranchPowerSeriesRingEquiv_X {n : ℕ} (hn : 1 ≤ n) :
    (originalOrbitBranchPowerSeriesRingEquiv hn PowerSeries.X).val =
      (originalBranchLaurentParameter hn)⁻¹ := by
  have hs := originalOrbitMarkedLaurentIntegerCoordinateEquiv_source hn
    (actualRationalInfinityStalkCoordinate n)
  rw [actualRationalInfinityStalkLocalization_coordinate] at hs
  have hx : Ladic.polynomialZeroStalkLaurentEmbedding (LaurentTower.Constants n)
      (algebraMap (PolynomialBase n) (Ladic.PolynomialZeroStalk (LaurentTower.Constants n)) Polynomial.X) =
        Ladic.powerSeriesLaurentIntegerRingEquiv (LaurentTower.Constants n) PowerSeries.X := by
    apply Subtype.ext
    rw [Ladic.polynomialZeroStalkLaurentEmbedding_algebraMap,
      Ladic.powerSeriesLaurentIntegerRingEquiv_X,
      IsScalarTower.algebraMap_apply (PolynomialBase n) (Base n)
        (LaurentSeries (LaurentTower.Constants n)), RatFunc.algebraMap_X]
  rw [hx] at hs
  have he : originalOrbitBranchPowerSeriesRingEquiv hn PowerSeries.X =
      originalOrbitInfinityStalkLaurentEmbedding hn (actualRationalInfinityStalkCoordinate n) := by
    apply (originalOrbitMarkedLaurentIntegerCoordinateEquiv hn).injective
    change originalOrbitMarkedLaurentIntegerCoordinateEquiv hn
      ((originalOrbitMarkedLaurentIntegerCoordinateEquiv hn).symm
        (Ladic.powerSeriesLaurentIntegerRingEquiv (LaurentTower.Constants n) PowerSeries.X)) = _
    exact ((originalOrbitMarkedLaurentIntegerCoordinateEquiv hn).apply_symm_apply _).trans hs.symm
  rw [he]
  exact originalOrbitInfinityStalkLaurentEmbedding_reciprocal hn

end Ree.RationalEquationField
