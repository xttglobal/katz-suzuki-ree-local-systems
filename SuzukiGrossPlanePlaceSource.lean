/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneFunctionSource
import Suzuki.SecondPoleValues
import Suzuki.SecondDiscrete
import Mathlib.RingTheory.Valuation.Discrete.RankOne

/-! A concrete marked place of the Suzuki plane field in the explicit
Laurent tower. The valuation is normalized to integer values by its
uniformizer. The images of x, z, v, and w have the pole orders in
Matthews, *Codes from the Suzuki function field*, §2. -/
noncomputable section
namespace Suzuki.GrossPlane
open Polynomial MonoidWithZeroHom Valuation.IsRankOneDiscrete
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
local notation "k" => GeometricConstants
local notation "K₀" => RatFunc GeometricConstants
variable (n : ℕ)
local notation "M" => SecondExtension k n
local notation "v" => secondValuation k n
local instance : Algebra k (FirstExtension k n) := firstConstantsAlgebra n

def rationalToTower : K₀ →+* M :=
  (algebraMap (FirstExtension k n) M).comp (firstRationalMap n).toRingHom

theorem rationalToTower_X : rationalToTower n RatFunc.X = secondR k n :=
  congrArg (algebraMap (FirstExtension k n) M) (firstRationalMap_X n)

private theorem tower_root : (equation n).eval₂ (rationalToTower n) (secondZ k n) = 0 := by
  rw [←Polynomial.eval_map]
  change ((additiveTowerPolynomial n _).map _).eval _ = _
  rw [additiveTowerPolynomial_map,additiveTowerPolynomial_eval,map_mul,map_pow,map_add,map_pow,
    rationalToTower_X,secondR_equation,secondZ_equation]
  exact CharTwo.add_self_eq_zero _

def toTower : FieldModel n →+* M :=
  AdjoinRoot.lift (rationalToTower n) (secondZ k n) (tower_root n)

theorem toTower_R : toTower n (R n) = secondR k n :=
  (AdjoinRoot.lift_of (tower_root n)).trans (rationalToTower_X n)

theorem toTower_Z : toTower n (Z n) = secondZ k n := AdjoinRoot.lift_root (tower_root n)

/-- The discrete integer valuation on the second Laurent field. -/
def integerValuation : Valuation M (WithZero (Multiplicative ℤ)) :=
  (v).restrict.map (.ofClass (valueGroup₀_equiv_withZeroMulInt (v)))
    (valueGroup₀_equiv_withZeroMulInt_strictMono (v)).monotone

def place : Valuation (FieldModel n) (WithZero (Multiplicative ℤ)) :=
  (integerValuation n).comap (toTower n)

private theorem normalized_value (x : M) (m : ℤ)
    (hx : v x = v (secondUniformizer k n) ^ (-m)) :
    integerValuation n x = WithZero.exp m := by
  let π := secondUniformizer k n
  have hπ : v π = generator (v) := geometricSecondUniformizer_isUniformizer n
  have h : (v).restrict x = (generator' (v) : ValueGroup₀ (.ofClass (v))) ^ (-m) := by
    apply ValueGroup₀.embedding_injective
    rw [Valuation.embedding_restrict,map_zpow₀,embedding_generator',←hπ]
    exact hx
  change valueGroup₀_equiv_withZeroMulInt (v) ((v).restrict x) = _
  rw [h,valueGroup₀_equiv_withZeroMulInt_apply_zpow,neg_neg]

theorem place_R : place n (R n) = WithZero.exp (q n : ℤ) := by
  change integerValuation n (toTower n (R n)) = _
  rw [toTower_R]
  exact normalized_value n _ _ (secondValuation_R_normalized k n)

theorem place_Z : place n (Z n) = WithZero.exp ((q n + h n : ℕ) : ℤ) := by
  change integerValuation n (toTower n (Z n)) = _
  rw [toTower_Z]
  exact normalized_value n _ _ (secondValuation_Z_normalized k n)

def auxiliaryA := towerAuxiliaryA n (R n) (Z n)
def auxiliaryB := towerAuxiliaryB n (R n) (Z n)

theorem place_A : place n (auxiliaryA n) = WithZero.exp ((q n + 2*h n : ℕ) : ℤ) := by
  change integerValuation n (toTower n (towerAuxiliaryA n (R n) (Z n))) = _
  simp only [towerAuxiliaryA,map_add,map_pow,toTower_R,toTower_Z]
  exact normalized_value n _ _ (secondValuation_A_normalized k n)

theorem place_B : place n (auxiliaryB n) = WithZero.exp ((q n + 2*h n + 1 : ℕ) : ℤ) := by
  change integerValuation n (toTower n (towerAuxiliaryB n (R n) (Z n))) = _
  simp only [towerAuxiliaryB,towerAuxiliaryA,map_add,map_pow,map_mul,toTower_R,toTower_Z]
  exact normalized_value n _ _ (secondValuation_B_normalized k n)

end Suzuki.GrossPlane
