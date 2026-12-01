/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneGenericFiberSource

/-! Starting with the global generic square of the geometric plane curve
over its explicit quotient, construct the marked infinite point on a
torus cover and its canonical completed field factor. -/
noncomputable section
namespace Suzuki.GrossPlane
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic GrossMonodromy
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries GeometricConstants
variable (n : ℕ) {Ω : Type} [Field Ω] [Algebra F Ω]
local notation "Q" => quotientField n
local notation "K" => FieldModel n
local instance : Algebra Q F := quotientCompletionAlgebra n
local instance : Algebra Q (CompletedField n) := quotientFactorAlgebra n
local notation "u" => wildInverseCoordinate («k» := k)
local notation "A" => F ⊗[Q] K
variable (Y : FiniteEtaleOver (multiplicativeLine k)) (P : Spec (.of (FieldModel n)) ⟶ Y.left)
    (generic : IsPullback P (Spec.map (CommRingCat.ofHom (algebraMap (quotientField n) (FieldModel n)))) Y.hom (quotientGenericPoint n))

private def wildFiberModel (point : Spec (.of K) ⟶ Y.left)
    (square : IsPullback point (Spec.map (CommRingCat.ofHom (algebraMap Q K))) Y.hom (quotientGenericPoint n)) :
    pullback Y.hom (multiplicativeLinePoint k F u) ≅ Spec (.of A) := by
  exact genericFiberIso («Q» := Q) («K» := K) («F» := F)
    Y.hom (quotientGenericPoint n) point square (multiplicativeLinePoint k F u) (complete_generic_point n)

private theorem wildFiberModel_base : (wildFiberModel n Y P generic).inv ≫ completedFibreStructure u Y =
    Spec.map (CommRingCat.ofHom (algebraMap F A)) := by
  exact genericFiberIso_base («Q» := Q) («K» := K) («F» := F)
    Y.hom (quotientGenericPoint n) P generic (multiplicativeLinePoint k F u) (complete_generic_point n)

variable (i : CompletedField n →ₐ[F] Ω)

def markedSchemePoint : (torusFiber (wildPoint («k» := k) (Ω := Ω))).obj Y :=
  (finiteEtaleFieldFiberPointEquiv (multiplicativeLinePoint k F u) Y).symm
    (quotientSchemePoint («F» := F) («A» := A) (M := CompletedField n) (Ω := Ω) (completedFibreStructure u Y) (wildFiberModel n Y P generic)
      (wildFiberModel_base n Y P generic) (markedFactor n) i)

theorem markedSchemePoint_lift : (markedSchemePoint n Y P generic i).val =
    Spec.map (CommRingCat.ofHom (i.toRingHom.comp (planeToCompleted n).toRingHom)) ≫ P := by
  change (Spec.map _ ≫ Spec.map _ ≫ (wildFiberModel n Y P generic).inv) ≫ pullback.fst _ _ = _
  rw [Category.assoc,Category.assoc]
  have h := (genericFiberIso_point («Q» := Q) («K» := K) («F» := F) Y.hom (quotientGenericPoint n) P generic (multiplicativeLinePoint k F u) (complete_generic_point n))
  change (wildFiberModel n Y P generic).inv ≫ pullback.fst _ _ = _ at h
  rw [h,←Category.assoc,←Spec.map_comp,←Category.assoc,←Spec.map_comp]
  apply congrArg (fun a => Spec.map a ≫ P)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change i (factorMap (markedFactor n) x) = i (planeToCompleted n x)
  exact congrArg i (markedFactor_right n x)

theorem canonicalWildFactor :
    Nonempty (CompletedField n ≃ₐ[F] (completedCoverFieldFactor (Ω := Ω) u Y (markedSchemePoint n Y P generic i)).L) := by
  letI : IsFinite Y.hom := Y.prop.1
  let p := quotientSchemePoint («F» := F) («A» := A) (M := CompletedField n) (Ω := Ω) (completedFibreStructure u Y) (wildFiberModel n Y P generic)
    (wildFiberModel_base n Y P generic) (markedFactor n) i
  have h : completedFibrePoint u Y (markedSchemePoint n Y P generic i) = p :=
    (finiteEtaleFieldFiberPointEquiv (multiplicativeLinePoint k F u) Y).apply_symm_apply p
  let D (r : FiniteFieldSchemePoints (Ω := Ω) (completedFibreStructure u Y)) : Prop :=
    Nonempty (CompletedField n ≃ₐ[F] (finiteFieldFactor _ r).L)
  change D (completedFibrePoint u Y (markedSchemePoint n Y P generic i))
  exact (congrArg D h).mpr (canonicalFactor_equiv _ _ _ _ i (markedFactor_onto n))

/-- No local field-factor identification, local valuation data or local
inertia transformation is an input to the construction on this fiber. -/
def publishedBranchOfGenericPlane :
    PublishedPlaneBranch n (completedCoverFieldFactor (Ω := Ω) u Y (markedSchemePoint n Y P generic i)).L :=
  publishedBranchOfEquiv n (canonicalWildFactor n Y P generic i).some

include P generic in
/-- The closed geometric target supplies the marked embedding. -/
theorem exists_markedBranch [IsAlgClosed Ω] :
    ∃ p : (torusFiber (wildPoint («k» := k) (Ω := Ω))).obj Y,
      Nonempty (PublishedPlaneBranch n (completedCoverFieldFactor u Y p).L) := by
  let j : CompletedField n →ₐ[F] Ω := IsAlgClosed.lift
  exact ⟨markedSchemePoint n Y P generic j,⟨publishedBranchOfGenericPlane n Y P generic j⟩⟩

end Suzuki.GrossPlane
