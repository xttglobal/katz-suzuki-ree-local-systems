/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTorusGenericSource

/-! The affine three-equation cover has the standard plane generic
fiber. It therefore carries the marked wild field factor without an
assumed global cover or generic identification. -/
noncomputable section
namespace Suzuki.GrossPlane
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme GrossMonodromy
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Spec
variable {T Q S K : Type} [CommRing T] [CommRing Q] [CommRing S] [CommRing K]
    [Algebra T Q] [Algebra T S] [Algebra T K] [Algebra Q K] [IsScalarTower T Q K]
    (f : S →ₐ[T] K) (e : Q ⊗[T] S ≃ₐ[Q] K) (he : ∀ x, e (1 ⊗ₜ[T] x) = f x)

include e he in
theorem affineTensorPullback : IsPullback (Spec.map (CommRingCat.ofHom f.toRingHom))
    (Spec.map (CommRingCat.ofHom (algebraMap Q K)))
    (Spec.map (CommRingCat.ofHom (algebraMap T S))) (Spec.map (CommRingCat.ofHom (algebraMap T Q))) := by
  apply IsPullback.flip
  let j := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  refine IsPullback.of_iso_pullback ?_ (j ≪≫ (pullbackSpecIso T Q S).symm) ?_ ?_
  · constructor
    rw [←Spec.map_comp,←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext ((IsScalarTower.algebraMap_eq T Q K).symm.trans f.comp_algebraMap.symm))
  · change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ (pullbackSpecIso T Q S).inv) ≫ _ = _
    rw [Category.assoc,pullbackSpecIso_inv_fst',←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext e.toAlgHom.comp_algebraMap)
  · change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ (pullbackSpecIso T Q S).inv) ≫ _ = _
    rw [Category.assoc,pullbackSpecIso_inv_snd,←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext he))
end Spec

local notation "k" => GeometricConstants
local notation "T" => LaurentPolynomial k
local notation "F" => LaurentSeries k
local notation "t₀" => inverseTorusUnit k
variable (n : ℕ)
local notation "Q" => quotientField n
local notation "K" => FieldModel n
local notation "Y₀" => planeTorusCover n
local instance : Algebra T Q := torusGenericAlgebra n
local instance : Algebra T K := torusPlaneAlgebra n

def planeGenericPoint : Spec (.of K) ⟶ (planeTorusCover n).left :=
  Spec.map (CommRingCat.ofHom (evalZStage n).toRingHom)

theorem planeGenericSquare : IsPullback (planeGenericPoint n)
    (Spec.map (CommRingCat.ofHom (algebraMap Q K))) (planeTorusCover n).hom (quotientGenericPoint n) := by
  change IsPullback (Spec.map _) _ (planeTorusMap n t₀) (Spec.map (CommRingCat.ofHom (algebraMap T Q)))
  rw [planeTorusMap_spec]
  exact affineTensorPullback (evalZStage n) (torusGenericEquiv n) (torusGenericMap_right n)

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
def planeWildPoint : (torusFiber (wildPoint («k» := k) (Ω := Ω))).obj Y₀ :=
  markedSchemePoint n Y₀ (planeGenericPoint n) (planeGenericSquare n)
    (IsAlgClosed.lift : CompletedField n →ₐ[F] Ω)

def planeTorusBranch : PublishedPlaneBranch n
    (completedCoverFieldFactor (wildInverseCoordinate («k» := k)) Y₀ (planeWildPoint (Ω := Ω) n)).L :=
  publishedBranchOfGenericPlane n Y₀ (planeGenericPoint n) (planeGenericSquare n)
    (IsAlgClosed.lift : CompletedField n →ₐ[F] Ω)

end Suzuki.GrossPlane
