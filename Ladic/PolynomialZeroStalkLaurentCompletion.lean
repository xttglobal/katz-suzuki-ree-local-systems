/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.PolynomialZeroLaurentIntegerCompletion
import Ladic.AdicRingEquivUniform
import Ladic.CompleteValuationHenselian
import Mathlib.AlgebraicGeometry.Scheme

/-! Complete the polynomial-zero structure-sheaf stalk with its
maximal-ideal-adic uniformity. Localization identifies this stalk with
the X-adic rational integer ring, and the Laurent-series completion
retains the polynomial germ X. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Topology
open scoped Topology LaurentSeries RatFunc WithZero
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

def polynomialZeroSpectrumPoint : Spec (CommRingCat.of (Polynomial K)) :=
  ⟨(Polynomial.idealX K).asIdeal, (Polynomial.idealX K).isPrime⟩

abbrev PolynomialZeroStalk :=
  (Spec (CommRingCat.of (Polynomial K))).presheaf.stalk (polynomialZeroSpectrumPoint K)

instance polynomialZeroStalkAlgebra : Algebra (Polynomial K) (PolynomialZeroStalk K) :=
  StructureSheaf.stalkAlgebra (CommRingCat.of (Polynomial K)) (polynomialZeroSpectrumPoint K)

instance polynomialZeroStalkLocalization :
    IsLocalization (Polynomial.idealX K).asIdeal.primeCompl (PolynomialZeroStalk K) :=
  StructureSheaf.IsLocalization.to_stalk
    (CommRingCat.of (Polynomial K)) (polynomialZeroSpectrumPoint K)

local instance polynomialZeroStalkWithIdeal : WithIdeal (PolynomialZeroStalk K) :=
  ⟨IsLocalRing.maximalIdeal _⟩

def polynomialZeroStalkIntegerRingEquiv :
    PolynomialZeroStalk K ≃+* (RatFunc.polynomialValuationX K).valuationSubring := by
  let e := IsLocalization.algEquiv (Polynomial.idealX K).asIdeal.primeCompl
    (PolynomialZeroStalk K)
    ((Polynomial.idealX K).valuationSubringAtPrime (RatFunc K))
  exact e.toRingEquiv.trans (RingEquiv.subringCongr
    (congrArg ValuationSubring.toSubring
      ((Polynomial.idealX K).valuationSubringAtPrime_eq_valuationSubring
        (K := RatFunc K))))

theorem polynomialZeroStalkIntegerRingEquiv_algebraMap (p : Polynomial K) :
    (polynomialZeroStalkIntegerRingEquiv K
      (algebraMap (Polynomial K) (PolynomialZeroStalk K) p)).val =
        algebraMap (Polynomial K) (RatFunc K) p := by
  change ((IsLocalization.algEquiv (Polynomial.idealX K).asIdeal.primeCompl
    (PolynomialZeroStalk K)
    ((Polynomial.idealX K).valuationSubringAtPrime (RatFunc K)))
      (algebraMap (Polynomial K) (PolynomialZeroStalk K) p)).val = _
  rw [AlgEquiv.commutes]
  rfl

def polynomialZeroStalkIntegerUniformEquiv :
    PolynomialZeroStalk K ≃ᵤ (RatFunc.polynomialValuationX K).valuationSubring := by
  letI : (RatFunc.polynomialValuationX K).IsNontrivial :=
    inferInstanceAs (((Polynomial.idealX K).valuation (RatFunc K)).IsNontrivial)
  letI : IsDiscreteValuationRing (RatFunc.polynomialValuationX K).valuationSubring :=
    inferInstance
  letI : IsUniformAddGroup (RatFunc.polynomialValuationX K).valuationSubring :=
    (RatFunc.polynomialValuationX K).valuationSubring.toSubring.toAddSubgroup.isUniformAddGroup
  exact maximalAdicRingEquivUniform rfl
    (valuationSubring_isAdic (RatFunc K) ℤᵐ⁰) (polynomialZeroStalkIntegerRingEquiv K)

def polynomialZeroIntegerPreimageUniformEquiv :
    (RatFunc.polynomialValuationX K).valuationSubring ≃ᵤ
      polynomialZeroIntegerPreimage K :=
  ((WithVal.uniformEquiv (v := RatFunc.polynomialValuationX K)
    (w := RatFunc.polynomialValuationX K) rfl Valuation.IsEquiv.refl).symm).subtype
    (fun x => by
      change RatFunc.polynomialValuationX K x ≤ 1 ↔
        WithVal.toVal (RatFunc.polynomialValuationX K) x ∈ polynomialZeroIntegerPreimage K
      rw [polynomialZeroIntegerPreimage_mem]
      rfl)

def polynomialZeroStalkLaurentEmbedding :
    PolynomialZeroStalk K → (Valued.v : Valuation (LaurentSeries K) ℤᵐ⁰).valuationSubring :=
  completionSubspaceRestriction (polynomialZeroIntegerEmbedding K)
    ((Valued.v : Valuation (LaurentSeries K) ℤᵐ⁰).valuationSubring : Set (LaurentSeries K)) ∘
      ((polynomialZeroStalkIntegerUniformEquiv K).trans
        (polynomialZeroIntegerPreimageUniformEquiv K))

theorem polynomialZeroStalkLaurentEmbedding_algebraMap (p : Polynomial K) :
    (polynomialZeroStalkLaurentEmbedding K
      (algebraMap (Polynomial K) (PolynomialZeroStalk K) p)).val =
        algebraMap (Polynomial K) (LaurentSeries K) p := by
  change algebraMap (RatFunc K) (LaurentSeries K)
    (polynomialZeroStalkIntegerRingEquiv K
      (algebraMap (Polynomial K) (PolynomialZeroStalk K) p)).val = _
  rw [polynomialZeroStalkIntegerRingEquiv_algebraMap]
  exact (IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K) p).symm

def polynomialZeroStalkLaurentCompletion : AbstractCompletion (PolynomialZeroStalk K) where
  space := (Valued.v : Valuation (LaurentSeries K) ℤᵐ⁰).valuationSubring
  coe := polynomialZeroStalkLaurentEmbedding K
  uniformStruct := inferInstance
  complete := (Valued.isClosed_valuationSubring (LaurentSeries K)).isComplete.completeSpace_coe
  separation := inferInstance
  isUniformInducing := by
    have hu : IsUniformInducing (completionSubspaceRestriction (polynomialZeroIntegerEmbedding K)
        ((Valued.v : Valuation (LaurentSeries K) ℤᵐ⁰).valuationSubring : Set (LaurentSeries K))) :=
      (polynomialZeroLaurentIntegerCompletion K).isUniformInducing
    exact hu.comp ((polynomialZeroStalkIntegerUniformEquiv K).trans
      (polynomialZeroIntegerPreimageUniformEquiv K)).isUniformInducing
  dense := by
    have hd : DenseRange (completionSubspaceRestriction (polynomialZeroIntegerEmbedding K)
        ((Valued.v : Valuation (LaurentSeries K) ℤᵐ⁰).valuationSubring : Set (LaurentSeries K))) :=
      (polynomialZeroLaurentIntegerCompletion K).dense
    have hc : Continuous (completionSubspaceRestriction (polynomialZeroIntegerEmbedding K)
        ((Valued.v : Valuation (LaurentSeries K) ℤᵐ⁰).valuationSubring : Set (LaurentSeries K))) :=
      (show IsUniformInducing (completionSubspaceRestriction (polynomialZeroIntegerEmbedding K)
        ((Valued.v : Valuation (LaurentSeries K) ℤᵐ⁰).valuationSubring : Set (LaurentSeries K)))
          from (polynomialZeroLaurentIntegerCompletion K).isUniformInducing).uniformContinuous.continuous
    exact hd.comp ((polynomialZeroStalkIntegerUniformEquiv K).trans
      (polynomialZeroIntegerPreimageUniformEquiv K)).surjective.denseRange hc

end Ladic
