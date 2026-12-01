/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTowerBaseSource
import SuzukiGrossPlaneTowerGenerationSource
import SuzukiGrossPlaneQuotientMapsSource

/-! A field factor of the scalar extension of the global Suzuki plane
field at the marked wild place. Its Laurent algebra uses the reciprocal
full quotient parameter and its degree is q²(q−1). -/
noncomputable section
namespace Suzuki.GrossPlane
open GrossMonodromy IntermediateField
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries GeometricConstants
variable (n : ℕ)
local notation "M" => SecondExtension k n
local notation "B" => TameBaseField k n (geometricFiniteEmbedding n)
local notation "Q" => quotientField n
local notation "K" => FieldModel n
local instance : Algebra k (FirstExtension k n) := firstConstantsAlgebra n

/-- The second tower with scalar structure from the full curve quotient. -/
def CompletedField := SecondExtension k n
local notation "L" => CompletedField n
instance : Field L := inferInstanceAs (Field M)
def towerEquiv : M ≃+* L := RingEquiv.refl M
instance : Algebra F L := ((towerEquiv n).toRingHom.comp (completedBaseMap n).toRingHom).toAlgebra

private theorem base_square : (algebraMap F L).comp (completedBaseEquiv n).symm.toRingHom =
    (towerEquiv n).toRingHom.comp (algebraMap B M) := by
  ext1 x
  change (towerEquiv n) (completedBaseMap n ((completedBaseEquiv n).symm x)) = _
  have h (y : F) : completedBaseMap n y = algebraMap B M (completedBaseEquiv n y) := rfl
  rw [h,RingEquiv.apply_symm_apply]
  rfl

instance : IsGalois F L := IsGalois.of_equiv_equiv (f := (completedBaseEquiv n).symm) (g := towerEquiv n) (base_square n)
instance : FiniteDimensional F L :=
  Module.Finite.of_equiv_equiv (completedBaseEquiv n).symm (towerEquiv n) (base_square n)

theorem completed_degree : Module.finrank F L = wildIndex n :=
  (Algebra.finrank_eq_of_equiv_equiv (completedBaseEquiv n).symm (towerEquiv n) (base_square n)).symm.trans
    (secondTameBase_finrank k n (geometricFiniteEmbedding n))

local instance : Algebra Q F := quotientCompletionAlgebra n
local instance : Algebra Q L := quotientFactorAlgebra n
local instance : IsScalarTower Q F L := quotientFactorTower n

private theorem quotient_square (u : Q) : toTower n (u : K) = completedBaseMap n (quotientCompletion n u) := by
  let f := (planeTowerHom n).comp (quotientField n).val
  let g := (completedBaseMap n).comp (quotientCompletion n)
  have h : f = g := by
    apply quotientHom_ext n
    change toTower n (baseCoordinate n : K) = completedBaseMap n (quotientCompletion n (baseCoordinate n))
    rw [baseCoordinate_val,completion_coordinate,completedBaseMap_coordinate]
  exact DFunLike.congr_fun h u

def planeToCompleted : K →ₐ[Q] L where
  __ := (towerEquiv n).toRingHom.comp (toTower n)
  commutes' x := congrArg (towerEquiv n) (quotient_square n x)

def markedFactor : F ⊗[Q] K →ₐ[F] L :=
  Algebra.TensorProduct.lift (Algebra.ofId F L) (planeToCompleted n) (fun _ _ => Commute.all ..)

theorem markedFactor_right (x : K) : factorMap (markedFactor n) x = (towerEquiv n) (toTower n x) := by
  change markedFactor n (1 ⊗ₜ[Q] x) = _
  rw [markedFactor,Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  rfl

theorem markedFactor_onto : Function.Surjective (markedFactor n) := by
  let A := (markedFactor n).range
  have hA : A.IsAlgebraic := fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  let S := hA.toIntermediateField.toSubfield.comap (towerEquiv n).toRingHom
  have hbase (a : B) : algebraMap B M a ∈ S := by
    change (towerEquiv n) (algebraMap B M a) ∈ A
    have he := DFunLike.congr_fun (base_square n) a
    exact he ▸ A.algebraMap_mem ((completedBaseEquiv n).symm a)
  have hplane (x : K) : toTower n x ∈ S := by
    change (towerEquiv n) (toTower n x) ∈ (markedFactor n).range
    exact ⟨1 ⊗ₜ[Q] x,markedFactor_right n x⟩
  have hgen : S = ⊤ := tower_generates n S hbase
    (toTower_R n ▸ hplane (R n)) (toTower_Z n ▸ hplane (Z n))
  intro y
  have hy : (towerEquiv n).symm y ∈ S := by rw [hgen]; trivial
  change (towerEquiv n) ((towerEquiv n).symm y) ∈ A at hy
  rwa [RingEquiv.apply_symm_apply] at hy

def markedValuation : Valuation L (WithZero (Multiplicative ℤ)) :=
  (integerValuation n).comap (towerEquiv n).symm.toRingHom

theorem markedFactor_place : (markedValuation n).comap (factorMap (markedFactor n)).toRingHom = place n := by
  ext x
  change integerValuation n ((towerEquiv n).symm (factorMap (markedFactor n) x)) = _
  rw [markedFactor_right,RingEquiv.symm_apply_apply]
  rfl

/-- The concrete wild branch satisfies the entire published interface. -/
def explicitPublishedBranch : PublishedPlaneBranch n L :=
  publishedBranchOfCompletion n (markedFactor n) (markedFactor_onto n) (markedValuation n)
    (markedFactor_place n) (completedBase_integral n)

end Suzuki.GrossPlane
