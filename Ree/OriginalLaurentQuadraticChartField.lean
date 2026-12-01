/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentExactCriticalCenterValues
import Ladic.ValuationExtensionConstruction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Tactic

/- A quadratic chart scale in a finite extension of the first-coordinate
field. Its valuation group is allowed to contain the half-integral chart
radius. -/
noncomputable section
namespace Ree.LaurentTower
open Polynomial
set_option autoImplicit false

instance (priority := 2000) originalFirstCoordinateClosureAlgebra (n : ℕ) :
    Algebra (firstField n) (AlgebraicClosure (firstField n)) :=
  AlgebraicClosure.instAlgebra (firstField n)

instance (priority := 2000) originalFirstCoordinateClosureSMul (n : ℕ) :
    SMul (firstField n) (AlgebraicClosure (firstField n)) :=
  (originalFirstCoordinateClosureAlgebra n).toSMul

instance (priority := 2000) originalFirstCoordinateClosureModule (n : ℕ) :
    Module (firstField n) (AlgebraicClosure (firstField n)) :=
  (originalFirstCoordinateClosureAlgebra n).toModule

def originalQuadraticScaleRadicand {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) : firstField n :=
  -1 / (originalFirstClusterS n ^ (3 * h n + 2) *
    originalExactCriticalCenter hn eta a ^ (m n - 2))

def originalQuadraticScaleInClosure {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) : AlgebraicClosure (firstField n) :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq
    (algebraMap (firstField n) (AlgebraicClosure (firstField n))
      (originalQuadraticScaleRadicand hn eta a)) (by decide : 0 < (2 : ℕ)))

theorem originalQuadraticScaleInClosure_square {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalQuadraticScaleInClosure hn eta a ^ 2 =
      algebraMap (firstField n) (AlgebraicClosure (firstField n))
        (originalQuadraticScaleRadicand hn eta a) :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq
    (algebraMap (firstField n) (AlgebraicClosure (firstField n))
      (originalQuadraticScaleRadicand hn eta a)) (by decide : 0 < (2 : ℕ)))

def originalQuadraticChartField {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    IntermediateField (firstField n) (AlgebraicClosure (firstField n)) :=
  IntermediateField.adjoin (firstField n) {originalQuadraticScaleInClosure hn eta a}

instance (priority := 2000) originalQuadraticChartAlgebra {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    Algebra (firstField n) (originalQuadraticChartField hn eta a) :=
  (originalQuadraticChartField hn eta a).toSubalgebra.algebra

instance (priority := 2000) originalQuadraticChartSMul {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    SMul (firstField n) (originalQuadraticChartField hn eta a) :=
  (originalQuadraticChartAlgebra hn eta a).toSMul

instance (priority := 2000) originalQuadraticChartModule {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    Module (firstField n) (originalQuadraticChartField hn eta a) :=
  (originalQuadraticChartAlgebra hn eta a).toModule

def originalQuadraticChartScale {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) : originalQuadraticChartField hn eta a :=
  ⟨originalQuadraticScaleInClosure hn eta a,
    IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩

theorem originalQuadraticChartScale_square {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalQuadraticChartScale hn eta a ^ 2 =
      algebraMap (firstField n) (originalQuadraticChartField hn eta a)
        (originalQuadraticScaleRadicand hn eta a) := by
  apply Subtype.ext
  exact originalQuadraticScaleInClosure_square hn eta a

theorem originalQuadraticScaleInClosure_integral {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    IsIntegral (firstField n) (originalQuadraticScaleInClosure hn eta a) := by
  refine ⟨X ^ 2 - C (originalQuadraticScaleRadicand hn eta a),
    monic_X_pow_sub_C _ (by decide), ?_⟩
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C,
    originalQuadraticScaleInClosure_square, sub_self]

instance originalQuadraticChartField_finite {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    FiniteDimensional (firstField n) (originalQuadraticChartField hn eta a) :=
  IntermediateField.adjoin.finiteDimensional (originalQuadraticScaleInClosure_integral hn eta a)

theorem originalQuadraticChartField_degree_le_two {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    Module.finrank (firstField n) (originalQuadraticChartField hn eta a) ≤ 2 := by
  have hdegree := IntermediateField.adjoin.finrank (originalQuadraticScaleInClosure_integral hn eta a)
  have he : aeval (originalQuadraticScaleInClosure hn eta a)
      (X ^ 2 - C (originalQuadraticScaleRadicand hn eta a)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C,
      originalQuadraticScaleInClosure_square, sub_self]
  have hbound : (minpoly (firstField n) (originalQuadraticScaleInClosure hn eta a)).natDegree ≤ 2 := by
    simpa only [natDegree_X_pow_sub_C] using natDegree_le_natDegree
      (minpoly.min (firstField n) (originalQuadraticScaleInClosure hn eta a)
        (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)) he)
  exact hdegree.le.trans hbound

def originalQuadraticChartValuationRing {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    ValuationSubring (originalQuadraticChartField hn eta a) :=
  Ladic.extensionValuationRing (firstCoordinateValuation n).valuationSubring
    (originalQuadraticChartField hn eta a)

def originalQuadraticChartValuation {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    Valuation (originalQuadraticChartField hn eta a)
      (originalQuadraticChartValuationRing hn eta a).ValueGroup :=
  Ladic.extensionValuation (firstCoordinateValuation n).valuationSubring
    (originalQuadraticChartField hn eta a)

instance originalQuadraticChartValuation_extends {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    (firstCoordinateValuation n).HasExtension (originalQuadraticChartValuation hn eta a) where
  val_isEquiv_comap :=
    (Valuation.isEquiv_valuation_valuationSubring (firstCoordinateValuation n)).trans
      (Ladic.extensionValuation_hasExtension (firstCoordinateValuation n).valuationSubring
        (originalQuadraticChartField hn eta a)).val_isEquiv_comap

theorem originalQuadraticChart_center_value {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalQuadraticChartValuation hn eta a
      (algebraMap (firstField n) (originalQuadraticChartField hn eta a)
        (originalExactCriticalCenter hn eta a)) = 1 :=
  (Valuation.HasExtension.val_map_eq_one_iff (firstCoordinateValuation n)
    (originalQuadraticChartValuation hn eta a) _).mpr
      (originalExactCriticalCenter_value hn eta a)

theorem originalQuadraticChart_pole_value_gt_one {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    1 < originalQuadraticChartValuation hn eta a
      (algebraMap (firstField n) (originalQuadraticChartField hn eta a) (originalFirstClusterS n)) := by
  simpa only [map_one] using
    (Valuation.HasExtension.val_map_lt_iff (firstCoordinateValuation n)
      (originalQuadraticChartValuation hn eta a) 1 (originalFirstClusterS n)).mpr
        (by simpa only [map_one] using originalFirstClusterS_value_gt_one n)

theorem originalQuadraticChartScale_squared_value {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalQuadraticChartValuation hn eta a (originalQuadraticChartScale hn eta a) ^ 2 =
      1 / originalQuadraticChartValuation hn eta a
        (algebraMap (firstField n) (originalQuadraticChartField hn eta a)
          (originalFirstClusterS n)) ^ (3 * h n + 2) := by
  let v := originalQuadraticChartValuation hn eta a
  let phi := algebraMap (firstField n) (originalQuadraticChartField hn eta a)
  have hc : v (phi (originalExactCriticalCenter hn eta a)) = 1 :=
    originalQuadraticChart_center_value hn eta a
  have hr : v (phi (originalQuadraticScaleRadicand hn eta a)) =
      1 / v (phi (originalFirstClusterS n)) ^ (3 * h n + 2) := by
    simp only [originalQuadraticScaleRadicand, map_div₀, map_neg, map_one,
      map_mul, map_pow, hc, one_pow, mul_one, v.map_neg, v.map_one]
  calc
    v (originalQuadraticChartScale hn eta a) ^ 2 = v (originalQuadraticChartScale hn eta a ^ 2) :=
      (v.map_pow (originalQuadraticChartScale hn eta a) 2).symm
    _ = v (phi (originalQuadraticScaleRadicand hn eta a)) :=
      congrArg v (originalQuadraticChartScale_square hn eta a)
    _ = _ := hr

end Ree.LaurentTower
