/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.LaurentSeries
import Ladic.DenseCompletionOpenSubspace

/-! The X-adic integral rational functions have their completion inside
Laurent series. Its target is exactly the power-series ring. The source
is the inverse image of the integer ring under the original dense
rational-function map; its membership condition is proved from the
X-adic valuation, rather than an assumed formal substitution. -/
noncomputable section
namespace Ladic
open Topology
open scoped Topology LaurentSeries RatFunc WithZero
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

def polynomialZeroIntegerEmbedding :
    WithVal (RatFunc.polynomialValuationX K) → LaurentSeries K :=
  fun x => algebraMap (RatFunc K) (LaurentSeries K) (WithVal.equiv _ x)

def polynomialZeroIntegerPreimage :
    Set (WithVal (RatFunc.polynomialValuationX K)) :=
  polynomialZeroIntegerEmbedding K ⁻¹'
    ((Valued.v : Valuation (LaurentSeries K) ℤᵐ⁰).valuationSubring : Set (LaurentSeries K))

theorem polynomialZeroIntegerPreimage_mem
    (x : WithVal (RatFunc.polynomialValuationX K)) :
    x ∈ polynomialZeroIntegerPreimage K ↔
      RatFunc.polynomialValuationX K (WithVal.equiv _ x) ≤ 1 := by
  change (PowerSeries.idealX K).valuation (LaurentSeries K)
    ((WithVal.equiv _ x : RatFunc K) : LaurentSeries K) ≤ 1 ↔ _
  rw [← RatFunc.valuation_eq_LaurentSeries_valuation]

def polynomialZeroLaurentIntegerCompletion :
    AbstractCompletion (polynomialZeroIntegerPreimage K) := by
  have hu : IsUniformInducing (polynomialZeroIntegerEmbedding K) :=
    (LaurentSeries.LaurentSeriesPkg K).isUniformInducing
  have hd : DenseRange (polynomialZeroIntegerEmbedding K) :=
    (LaurentSeries.LaurentSeriesPkg K).dense
  exact completionOfOpenClosedSubspace (polynomialZeroIntegerEmbedding K)
    ((Valued.v : Valuation (LaurentSeries K) ℤᵐ⁰).valuationSubring : Set (LaurentSeries K))
    ⟨hu,
      (algebraMap (RatFunc K) (LaurentSeries K)).injective.comp
        (WithVal.equiv (RatFunc.polynomialValuationX K)).injective⟩
    hd
    (Valued.isOpen_valuationSubring (LaurentSeries K))
    (Valued.isClosed_valuationSubring (LaurentSeries K))

def powerSeriesLaurentIntegerRingHom :
    PowerSeries K →+* (Valued.v : Valuation (LaurentSeries K) ℤᵐ⁰).valuationSubring :=
  (HahnSeries.ofPowerSeries ℤ K).codRestrict
    (Valued.v : Valuation (LaurentSeries K) ℤᵐ⁰).valuationSubring.toSubring
    (fun p => (LaurentSeries.val_le_one_iff_eq_coe K _).mpr ⟨p, rfl⟩)

def powerSeriesLaurentIntegerRingEquiv :
    PowerSeries K ≃+* (Valued.v : Valuation (LaurentSeries K) ℤᵐ⁰).valuationSubring :=
  RingEquiv.ofBijective (powerSeriesLaurentIntegerRingHom K) (by
    constructor
    · intro p q hpq
      exact HahnSeries.ofPowerSeries_injective (congrArg Subtype.val hpq)
    · intro x
      obtain ⟨p, hp⟩ := (LaurentSeries.val_le_one_iff_eq_coe K x.val).mp x.property
      exact ⟨p, Subtype.ext hp⟩)

theorem powerSeriesLaurentIntegerRingEquiv_coe (p : PowerSeries K) :
    (powerSeriesLaurentIntegerRingEquiv K p).val = HahnSeries.ofPowerSeries ℤ K p := rfl

theorem powerSeriesLaurentIntegerRingEquiv_X :
    (powerSeriesLaurentIntegerRingEquiv K PowerSeries.X).val =
      (RatFunc.X : RatFunc K) := by
  change ((PowerSeries.X : PowerSeries K) : LaurentSeries K) =
    ((RatFunc.X : RatFunc K) : LaurentSeries K)
  rw [PowerSeries.coe_X, RatFunc.coe_X]

end Ladic
