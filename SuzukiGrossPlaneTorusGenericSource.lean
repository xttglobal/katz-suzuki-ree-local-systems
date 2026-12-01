/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTorusEvaluationSource

/-! The generic algebra of the explicit three-equation cover is the
standard Suzuki plane field. Generation gives surjectivity, and the
two independent degree calculations give injectivity. -/
noncomputable section
namespace Suzuki.GrossPlane
open CategoryTheory AlgebraicGeometry Polynomial IntermediateField
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
local notation "k" => GeometricConstants
local notation "T" => LaurentPolynomial k
local notation "t₀" => inverseTorusUnit k
variable (n : ℕ)
local notation "Q" => quotientField n
local notation "K" => FieldModel n
local notation "U₀" => EtaleMonicEquation.Ring (uStage n t₀)
local notation "R₀" => EtaleMonicEquation.Ring (rStage n t₀)
local notation "S" => EtaleMonicEquation.Ring (zStage n t₀)
local instance : Algebra T Q := torusGenericAlgebra n
local instance : Algebra T K := torusPlaneAlgebra n

def torusGenericMap : Q ⊗[T] S →ₐ[Q] K :=
  Algebra.TensorProduct.lift (Algebra.ofId Q K) (evalZStage n) (fun _ _ => Commute.all ..)

theorem torusGenericMap_right (x : S) : torusGenericMap n (1 ⊗ₜ[T] x) = evalZStage n x := by
  rw [torusGenericMap,Algebra.TensorProduct.lift_tmul,map_one,one_mul]

private theorem positive_degree : 0 < Module.finrank Q K := by
  rw [quotient_degree]
  have hq := q_gt_one n
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (pow_pos (by omega) _)) (by omega)

theorem torusGenericMap_onto : Function.Surjective (torusGenericMap n) := by
  letI : FiniteDimensional Q K := .of_finrank_pos (positive_degree n)
  let D := (torusGenericMap n).range
  let H : D.IsAlgebraic := fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  have hr : R n ∈ H.toIntermediateField := ⟨1 ⊗ₜ[T] (algebraMap R₀ S (rStage n t₀).root),
    (torusGenericMap_right n _).trans (evalZStage_R n)⟩
  have hz : Z n ∈ H.toIntermediateField := ⟨1 ⊗ₜ[T] (zStage n t₀).root,
    (torusGenericMap_right n _).trans (evalZStage_Z n)⟩
  have htop : H.toIntermediateField = ⊤ := by
    apply top_unique
    rw [←quotientField_generate n]
    exact adjoin_le_iff.mpr (Set.insert_subset hr (Set.singleton_subset_iff.mpr hz))
  intro x
  exact (show x ∈ H.toIntermediateField by rw [htop]; trivial)

theorem torusGenericMap_degree : Module.finrank Q (Q ⊗[T] S) = Module.finrank Q K := by
  letI : Module.Free T R₀ := Module.Free.trans («S» := U₀)
  letI : Module.Free T S := Module.Free.trans («S» := R₀)
  rw [Module.finrank_baseChange,planeTorus_degree,quotient_degree]

def torusGenericEquiv : Q ⊗[T] S ≃ₐ[Q] K := by
  letI : FiniteDimensional Q K := .of_finrank_pos (positive_degree n)
  letI : FiniteDimensional Q (Q ⊗[T] S) := .of_finrank_pos ((torusGenericMap_degree n).symm ▸ positive_degree n)
  exact AlgEquiv.ofBijective (torusGenericMap n)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (torusGenericMap_degree n)
      (f := (torusGenericMap n).toLinearMap)).mpr (torusGenericMap_onto n),torusGenericMap_onto n⟩

end Suzuki.GrossPlane
