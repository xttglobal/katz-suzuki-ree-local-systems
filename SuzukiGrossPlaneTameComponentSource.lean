/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTameFactorSource
import SuzukiGrossPlaneTorusBranchSource
import SuzukiGrossPlaneComponentPointsSource

/-! Geometric points on the component defined by the tame Kummer
factor are the embeddings of its degree-e field over the Laurent base. -/
noncomputable section
namespace Suzuki.GrossPlane
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme GrossMonodromy Ladic
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries k
local notation "T" => LaurentPolynomial k
local notation "t₀" => inverseTorusUnit k
local notation "w" => wildInverseCoordinate («k» := k)
variable (n : ℕ) {Ω : Type} [Field Ω] [Algebra F Ω]
local notation "L" => TameCompletedField n
local notation "S" => EtaleMonicEquation.Ring (zStage n t₀)
local notation "Y₀" => planeTorusCover n
local notation "A" => F ⊗[T] S
local notation "ξ" => descendedPoint («k» := k) (Ω := Ω) w⁻¹
local instance : Algebra T F := tameTorusAlgebra
local instance : Algebra F L := tameLaurentAlgebra n
local instance : NeZero (e n : k) := ⟨suzukiKummer_nonzero k n⟩

private theorem tameChartSquare : IsPullback
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S →ₐ[T] A).toRingHom))
    (Spec.map (CommRingCat.ofHom (algebraMap F A)))
    (planeTorusCover n).hom (multiplicativeLinePoint k F w⁻¹) := by
  change IsPullback _ _ (planeTorusMap n t₀) (Spec.map (CommRingCat.ofHom (algebraMap T F)))
  rw [planeTorusMap_spec]
  exact affineTensorPullback _ (AlgEquiv.refl : A ≃ₐ[F] A) (fun _ => rfl)

private def tameComponentModel :
    pullback (planeTorusCover n).hom (multiplicativeLinePoint k F w⁻¹) ≅ Spec (.of A) :=
  (tameChartSquare n).isoPullback.symm

private theorem tameComponentModel_base :
    (tameComponentModel n).inv ≫ completedFibreStructure w⁻¹ Y₀ =
      Spec.map (CommRingCat.ofHom (algebraMap F A)) := (tameChartSquare n).isoPullback_hom_snd

def tamePointOfEmbedding (i : L →ₐ[F] Ω) : (torusFiber ξ).obj Y₀ :=
  (finiteEtaleFieldFiberPointEquiv (Ω := Ω) (multiplicativeLinePoint k F w⁻¹) Y₀).symm
    (quotientSchemePoint (completedFibreStructure w⁻¹ Y₀) (tameComponentModel n)
      (tameComponentModel_base n) (tameFactor n) i)

def onTameComponent (i : L →ₐ[F] Ω) (y : (torusFiber ξ).obj Y₀) : Prop :=
  Set.range (completedFibrePoint w⁻¹ Y₀ (tamePointOfEmbedding n i)).val =
  Set.range (completedFibrePoint w⁻¹ Y₀ y).val

def tameComponentEmbeddings (i : L →ₐ[F] Ω) :
    (L →ₐ[F] Ω) ≃ {y : (torusFiber ξ).obj Y₀ // onTameComponent n i y} :=
  componentOverPoint (completedFibreStructure w⁻¹ Y₀) (tameComponentModel n) (tameComponentModel_base n)
    (tameFactor n) (tameFactor_onto n) i
    (finiteEtaleFieldFiberPointEquiv (Ω := Ω) (multiplicativeLinePoint k F w⁻¹) Y₀)

theorem tameComponent_card (i : L →ₐ[F] Ω) :
    Nat.card {y : (torusFiber ξ).obj Y₀ // onTameComponent n i y} = e n := by
  letI : Algebra L Ω := i.toRingHom.toAlgebra
  letI : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  exact (Nat.card_congr (tameComponentEmbeddings n i).symm).trans
    ((Nat.card_congr (Normal.algHomEquivAut (E := L) F Ω)).trans
      ((IsGalois.card_aut_eq_finrank F L).trans (power_degree k (e n) (e_pos n))))

end Suzuki.GrossPlane
