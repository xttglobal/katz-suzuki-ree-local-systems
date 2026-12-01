/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneExplicitFactorSource

/-! A comparison over the full Laurent quotient identifies the branch on
the geometric cover fiber. -/
noncomputable section
namespace Suzuki.GrossPlane
open GrossMonodromy
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries GeometricConstants
variable (n : ℕ) {L : Type} [Field L] [Algebra F L]
local notation "Q" => quotientField n
local notation "K" => FieldModel n
local instance : Algebra Q F := quotientCompletionAlgebra n
local instance : Algebra Q L := quotientFactorAlgebra n
local instance : IsScalarTower Q F L := quotientFactorTower n

def publishedBranchOfEquiv (i : CompletedField n ≃ₐ[F] L) : PublishedPlaneBranch n L := by
  letI : IsGalois F L := IsGalois.of_algEquiv i
  let π := i.toAlgHom.comp (markedFactor n)
  have h (x : K) : factorMap π x = i (factorMap (markedFactor n) x) := rfl
  let v := (markedValuation n).comap i.symm.toRingHom
  apply publishedBranchOfCompletion n π (i.surjective.comp (markedFactor_onto n)) v
  · ext x
    change markedValuation n (i.symm (factorMap π x)) = _
    rw [h,i.symm_apply_apply]
    exact DFunLike.congr_fun (markedFactor_place n) x
  · intro a
    change markedValuation n (i.symm (algebraMap F L (seriesInclusion k a))) ≤ 1
    rw [i.symm.commutes]
    exact completedBase_integral n a

end Suzuki.GrossPlane
