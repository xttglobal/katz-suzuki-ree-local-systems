/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateSchemeAtlasLength
public import Ladic.RationalChartRamification
import Ree.IntermediateAtlasPointLength
import Ladic.RationalWildDifferentialOrder

/-! Tame and wild ramification bounds for the intermediate curve. The index
is Mathlib's Ideal.ramificationIdx for the rational chart map. In
characteristic three, tame means that three does not divide this index. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry

def reeIntermediateAtlasRamificationIndex (n : ℕ) (s t : Bool) (c : LaurentTower.Constants n)
    (hc : (reeIntermediateAtlasCoordinate n s t).denom.eval c ≠ 0) : ℕ :=
  Ladic.rationalChartRamificationIndex (reeIntermediateAtlasCoordinate n s t).num
    (reeIntermediateAtlasCoordinate n s t).denom
    (Ladic.rationalChartPoint (reeIntermediateAtlasCoordinate n s t).denom c hc)

theorem reeIntermediateAtlasRamificationIndex_eq (n : ℕ) (s t : Bool) (c : LaurentTower.Constants n)
    (hc : (reeIntermediateAtlasCoordinate n s t).denom.eval c ≠ 0) :
    reeIntermediateAtlasRamificationIndex n s t c hc =
      (Ladic.rationalFiberPolynomial (reeIntermediateAtlasCoordinate n s t).num
        (reeIntermediateAtlasCoordinate n s t).denom c).rootMultiplicity c :=
  Ladic.rationalChartPoint_ramificationIndex _ _ c hc (reeIntermediateAtlasWronskian_ne_zero n s t)

theorem reeIntermediateAtlasRamificationIndex_pos (n : ℕ) (s t : Bool) (c : LaurentTower.Constants n)
    (hc : (reeIntermediateAtlasCoordinate n s t).denom.eval c ≠ 0) :
    0 < reeIntermediateAtlasRamificationIndex n s t c hc :=
  Ladic.rationalChartPoint_ramificationIndex_pos _ _ c hc (reeIntermediateAtlasWronskian_ne_zero n s t)

set_option backward.isDefEq.respectTransparency false in
theorem reeIntermediateCurve_stalk_length_valid_chart (n : ℕ) (s t : Bool)
    (c : LaurentTower.Constants n) (hc : (reeIntermediateAtlasCoordinate n s t).denom.eval c ≠ 0) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (baseCoordinateChart n s ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) =
        ((Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n s t)).rootMultiplicity c : ℕ∞) := by
  have hp := reeIntermediateAtlasPoint_source n s t c hc
  have hl := reeIntermediateCurve_stalk_length_atlas n s t
    (reeIntermediateAtlasPoint n s t c hc) c (Ladic.rationalChartPoint_under _ c hc)
  exact (congrArg (Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)) hp).symm.trans hl

theorem reeIntermediateCurve_stalk_length_tame (n : ℕ) (s t : Bool)
    (c : LaurentTower.Constants n) (hc : (reeIntermediateAtlasCoordinate n s t).denom.eval c ≠ 0)
    (he : ¬ 3 ∣ reeIntermediateAtlasRamificationIndex n s t c hc) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (baseCoordinateChart n s ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) =
        ((reeIntermediateAtlasRamificationIndex n s t c hc - 1 : ℕ) : ℕ∞) := by
  have heK : (reeIntermediateAtlasRamificationIndex n s t c hc : LaurentTower.Constants n) ≠ 0 :=
    (CharP.cast_eq_zero_iff (LaurentTower.Constants n) 3 _).not.mpr he
  have hh := Ladic.rationalFiberPolynomial_tame_order
    (reeIntermediateAtlasCoordinate n s t).num (reeIntermediateAtlasCoordinate n s t).denom
    c hc (reeIntermediateAtlasWronskian_ne_zero n s t)
    (by rwa [← reeIntermediateAtlasRamificationIndex_eq n s t c hc])
  have heq : (Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n s t)).rootMultiplicity c =
      reeIntermediateAtlasRamificationIndex n s t c hc - 1 :=
    hh.trans (congrArg (fun m : ℕ => m - 1) (reeIntermediateAtlasRamificationIndex_eq n s t c hc).symm)
  exact (reeIntermediateCurve_stalk_length_valid_chart n s t c hc).trans
    (congrArg (fun m : ℕ => (m : ℕ∞)) heq)

theorem reeIntermediateCurve_stalk_length_ramification_lower (n : ℕ) (s t : Bool)
    (c : LaurentTower.Constants n) (hc : (reeIntermediateAtlasCoordinate n s t).denom.eval c ≠ 0) :
    ((reeIntermediateAtlasRamificationIndex n s t c hc - 1 : ℕ) : ℕ∞) ≤
      Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
        (baseCoordinateChart n s ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) := by
  have hh := Ladic.rationalFiberPolynomial_order_lower
    (reeIntermediateAtlasCoordinate n s t).num (reeIntermediateAtlasCoordinate n s t).denom
    c hc (reeIntermediateAtlasWronskian_ne_zero n s t)
  have heq := reeIntermediateAtlasRamificationIndex_eq n s t c hc
  have hnat : reeIntermediateAtlasRamificationIndex n s t c hc - 1 ≤
      (Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n s t)).rootMultiplicity c := by
    simpa only [heq, Ladic.rationalWronskian] using hh
  exact (Nat.cast_le.mpr hnat).trans_eq (reeIntermediateCurve_stalk_length_valid_chart n s t c hc).symm

theorem reeIntermediateCurve_stalk_length_wild (n : ℕ) (s t : Bool)
    (c : LaurentTower.Constants n) (hc : (reeIntermediateAtlasCoordinate n s t).denom.eval c ≠ 0)
    (he : 3 ∣ reeIntermediateAtlasRamificationIndex n s t c hc) :
    (reeIntermediateAtlasRamificationIndex n s t c hc : ℕ∞) ≤
      Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
        (baseCoordinateChart n s ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) := by
  have heK : (reeIntermediateAtlasRamificationIndex n s t c hc : LaurentTower.Constants n) = 0 :=
    (CharP.cast_eq_zero_iff (LaurentTower.Constants n) 3 _).mpr he
  have hh := Ladic.rationalFiberPolynomial_wild_order
    (reeIntermediateAtlasCoordinate n s t).num (reeIntermediateAtlasCoordinate n s t).denom
    c hc (reeIntermediateAtlasWronskian_ne_zero n s t)
    (by rwa [← reeIntermediateAtlasRamificationIndex_eq n s t c hc])
  have hnat : reeIntermediateAtlasRamificationIndex n s t c hc ≤
      (Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n s t)).rootMultiplicity c := by
    simpa only [reeIntermediateAtlasRamificationIndex_eq n s t c hc, Ladic.rationalWronskian] using hh
  exact (Nat.cast_le.mpr hnat).trans_eq (reeIntermediateCurve_stalk_length_valid_chart n s t c hc).symm

theorem reeIntermediateCurve_stalk_length_tame_iff (n : ℕ) (s t : Bool)
    (c : LaurentTower.Constants n) (hc : (reeIntermediateAtlasCoordinate n s t).denom.eval c ≠ 0) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (baseCoordinateChart n s ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) =
        ((reeIntermediateAtlasRamificationIndex n s t c hc - 1 : ℕ) : ℕ∞) ↔
      ¬ 3 ∣ reeIntermediateAtlasRamificationIndex n s t c hc := by
  constructor
  · intro hlen he
    have hb := (reeIntermediateCurve_stalk_length_wild n s t c hc he).trans_eq hlen
    have hn : reeIntermediateAtlasRamificationIndex n s t c hc ≤
        reeIntermediateAtlasRamificationIndex n s t c hc - 1 := Nat.cast_le.mp hb
    have hp := reeIntermediateAtlasRamificationIndex_pos n s t c hc
    omega
  · exact reeIntermediateCurve_stalk_length_tame n s t c hc

theorem reeIntermediateCurve_stalk_length_zero_iff_index_one (n : ℕ) (s t : Bool)
    (c : LaurentTower.Constants n) (hc : (reeIntermediateAtlasCoordinate n s t).denom.eval c ≠ 0) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (baseCoordinateChart n s ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) = 0 ↔
        reeIntermediateAtlasRamificationIndex n s t c hc = 1 := by
  constructor
  · intro hlen
    have hb := (reeIntermediateCurve_stalk_length_ramification_lower n s t c hc).trans_eq hlen
    have hn : reeIntermediateAtlasRamificationIndex n s t c hc - 1 ≤ 0 :=
      Nat.cast_le.mp hb
    have hp := reeIntermediateAtlasRamificationIndex_pos n s t c hc
    omega
  · intro he
    have ht : ¬ 3 ∣ reeIntermediateAtlasRamificationIndex n s t c hc := by rw [he]; norm_num
    have hl := reeIntermediateCurve_stalk_length_tame n s t c hc ht
    simpa only [he, Nat.sub_self, Nat.cast_zero] using hl

end Ree.RationalEquationField
