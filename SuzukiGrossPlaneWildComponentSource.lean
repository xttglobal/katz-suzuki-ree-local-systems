/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTorusRegularSource
import SuzukiGrossPlaneComponentPointsSource

/-! The points over the marked wild component are precisely the
embeddings of the explicit complete field. Their number is its
degree q²(q−1), for every parameter n. -/
noncomputable section
namespace Suzuki.GrossPlane
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic GrossMonodromy
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries k
variable (n : ℕ) {Ω : Type} [Field Ω] [Algebra F Ω]
local notation "Q" => quotientField n
local notation "K" => FieldModel n
local notation "M" => CompletedField n
local notation "Y₀" => planeTorusCover n
local notation "u" => wildInverseCoordinate («k» := k)
local notation "ξ" => wildPoint («k» := k) (Ω := Ω)
local notation "A" => F ⊗[Q] K
local instance : Algebra Q F := quotientCompletionAlgebra n

def wildPointOfEmbedding (j : M →ₐ[F] Ω) : (torusFiber ξ).obj Y₀ :=
  markedSchemePoint n Y₀ (planeGenericPoint n) (planeGenericSquare n) j

def onWildComponent (i : M →ₐ[F] Ω) (y : (torusFiber ξ).obj Y₀) : Prop :=
  Set.range (completedFibrePoint u Y₀ (wildPointOfEmbedding n i)).val =
  Set.range (completedFibrePoint u Y₀ y).val

private def componentModel : pullback (planeTorusCover n).hom (multiplicativeLinePoint k F u) ≅ Spec (.of A) :=
  genericFiberIso («Q» := Q) («K» := K) («F» := F) (planeTorusCover n).hom (quotientGenericPoint n)
    (planeGenericPoint n) (planeGenericSquare n) (multiplicativeLinePoint k F u) (complete_generic_point n)

private theorem componentModel_base : (componentModel n).inv ≫ completedFibreStructure u Y₀ =
    Spec.map (CommRingCat.ofHom (algebraMap F A)) :=
  genericFiberIso_base («Q» := Q) («K» := K) («F» := F) (planeTorusCover n).hom (quotientGenericPoint n)
    (planeGenericPoint n) (planeGenericSquare n) (multiplicativeLinePoint k F u) (complete_generic_point n)

def wildComponentEmbeddings (i : M →ₐ[F] Ω) :
    (M →ₐ[F] Ω) ≃ {y : (torusFiber ξ).obj Y₀ // onWildComponent n i y} :=
  componentOverPoint (completedFibreStructure u Y₀) (componentModel n) (componentModel_base n)
    (markedFactor n) (markedFactor_onto n) i (finiteEtaleFieldFiberPointEquiv (Ω := Ω) (multiplicativeLinePoint k F u) Y₀)

theorem wildComponentEmbeddings_val (i j : M →ₐ[F] Ω) :
    (wildComponentEmbeddings n i j).val = wildPointOfEmbedding n j :=
  componentOverPoint_val (completedFibreStructure u Y₀) (componentModel n) (componentModel_base n)
    (markedFactor n) (markedFactor_onto n) i (finiteEtaleFieldFiberPointEquiv (Ω := Ω) (multiplicativeLinePoint k F u) Y₀) j

theorem wildComponent_card (i : M →ₐ[F] Ω) :
    Nat.card {y : (torusFiber ξ).obj Y₀ // onWildComponent n i y} = wildIndex n := by
  letI : Algebra M Ω := i.toRingHom.toAlgebra
  letI : IsScalarTower F M Ω := IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  exact (Nat.card_congr (wildComponentEmbeddings n i).symm).trans
    ((Nat.card_congr (Normal.algHomEquivAut (E := M) F Ω)).trans ((IsGalois.card_aut_eq_finrank F M).trans (completed_degree n)))

end Suzuki.GrossPlane
