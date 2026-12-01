/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTorusCoverSource
import SuzukiGrossPlaneGlobalDegreeSource

/-! Evaluation of the torus coordinate algebra in the plane field. Its
three universal generators map to U, R and Z. -/
noncomputable section
namespace Suzuki.GrossPlane
open CategoryTheory AlgebraicGeometry Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
local notation "k" => GeometricConstants
local notation "T" => LaurentPolynomial k
local notation "t₀" => inverseTorusUnit k
variable (n : ℕ)
local notation "Q" => quotientField n
local notation "K" => FieldModel n
local notation "U₀" => EtaleMonicEquation.Ring (uStage n t₀)
local notation "R₀" => EtaleMonicEquation.Ring (rStage n t₀)
local notation "S" => EtaleMonicEquation.Ring (zStage n t₀)

abbrev torusGenericAlgebra : Algebra T Q :=
  (LaurentPolynomial.eval₂ (algebraMap k Q) (genericUnit n)).toAlgebra
local instance : Algebra T Q := torusGenericAlgebra n
abbrev torusPlaneAlgebra : Algebra T K := ((algebraMap Q K).comp (algebraMap T Q)).toAlgebra
local instance : Algebra T K := torusPlaneAlgebra n
instance torusPlaneTower : IsScalarTower T Q K := IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem torusGeneric_coordinate : algebraMap T Q (t₀ : T) = baseCoordinate n := by
  change (LaurentPolynomial.eval₂ (algebraMap k Q) (genericUnit n)) (LaurentPolynomial.T (-1)) = _
  rw [LaurentPolynomial.eval₂_T,zpow_neg_one]
  rfl

private theorem scalarCoordinate : algebraMap T K (t₀ : T) = quotientCoordinate n :=
  (congrArg (algebraMap Q K) (torusGeneric_coordinate n)).trans (baseCoordinate_val n)

private theorem borel_ne_zero : borelCoordinate n ≠ 0 := by
  intro hn
  have h := place_borelCoordinate n
  rw [hn,map_zero] at h
  exact WithZero.exp_ne_zero h.symm

def evalUStage : U₀ →ₐ[T] K :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId T K) (borelCoordinate n) (by
    change (torusEquation n t₀).eval₂ (algebraMap T K) (borelCoordinate n) = 0
    simp only [torusEquation,eval₂_sub,eval₂_pow,eval₂_mul,eval₂_C,eval₂_X,dicksonNumerator,
      eval₂_add,eval₂_one,scalarCoordinate]
    exact sub_eq_zero.mpr ((div_mul_cancel₀ _ (pow_ne_zero _ (borel_ne_zero n))).symm))

theorem evalUStage_root : evalUStage n (uStage n t₀).root = borelCoordinate n :=
  AdjoinRoot.liftAlgHom_root ..

def evalRStage : R₀ →ₐ[T] K :=
  AdjoinRoot.liftAlgHom _ (evalUStage n) (R n) (by
    change (torusREquation n (uStage n t₀).root).eval₂ (evalUStage n) (R n) = 0
    simp only [torusREquation,additivePolynomial,eval₂_sub,eval₂_pow,eval₂_add,eval₂_X,eval₂_C,
      RingHom.coe_coe,evalUStage_root,borelCoordinate,sub_self])

theorem evalRStage_root : evalRStage n (rStage n t₀).root = R n :=
  AdjoinRoot.liftAlgHom_root ..

def evalZStage : S →ₐ[T] K :=
  AdjoinRoot.liftAlgHom _ (evalRStage n) (Z n) (by
    change (torusZEquation n (zCoefficient n t₀)).eval₂ (evalRStage n) (Z n) = 0
    simp only [torusZEquation,additivePolynomial,eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_C,
      RingHom.coe_coe]
    simp only [zCoefficient,map_mul,map_pow,map_add,evalRStage_root,relation,sub_self])

theorem evalZStage_R : evalZStage n (algebraMap R₀ S (rStage n t₀).root) = R n :=
  (AdjoinRoot.liftAlgHom_of ..).trans (evalRStage_root n)

theorem evalZStage_Z : evalZStage n (zStage n t₀).root = Z n := AdjoinRoot.liftAlgHom_root ..

end Suzuki.GrossPlane
