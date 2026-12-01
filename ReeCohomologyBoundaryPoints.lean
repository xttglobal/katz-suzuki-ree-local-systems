/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteProperCoproduct
import FiniteCompactOpenCohomology
import Ladic.CoefficientOpenNativeUnitRestriction
import Ladic.CoefficientHZero
import Ladic.SepClosedGlobalCohomology
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! The reduced support of a finite scheme over an algebraically closed
field is a disjoint union of rational closed points. Its degree-zero
cohomology consists of all functions on these points and its positive
cohomology vanishes. -/
noncomputable section
namespace Katz.FiniteBoundary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Ladic
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme}
  (p : Z ⟶ Spec (.of K)) [IsFinite p]
include p

private theorem artinian : IsLocallyArtinian Z :=
  IsLocallyArtinian.of_locallyQuasiFinite p

theorem finitePoints : Finite Z := by
  letI := artinian p
  letI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace p
  exact finite_of_compact_of_discrete

private theorem pointClosed (z : Z) : IsClosed ({z} : Set Z) := by
  letI := artinian p
  exact isClosed_singleton

def boundaryPoint (z : Z) : Spec (.of K) ⟶ Z := pointOfClosedPoint p z (pointClosed p z)

@[simp] theorem boundaryPoint_apply (z : Z) (x : Spec (.of K)) : boundaryPoint p z x = z :=
  pointOfClosedPoint_apply _ _ _ _

instance boundaryPoint_closed (z : Z) : IsClosedImmersion (boundaryPoint p z) :=
  isClosedImmersion_of_comp_eq_id p (boundaryPoint p z) (pointOfClosedPoint_comp p z (pointClosed p z))

local notation "points" => fun _ : Z => Spec (.of K)
def boundaryPointUnion : (∐ points) ⟶ Z := Sigma.desc (boundaryPoint p)

@[simp] theorem boundaryPointUnion_ι (z : Z) :
    Sigma.ι points z ≫ boundaryPointUnion p = boundaryPoint p z := Sigma.ι_desc _ _

theorem boundaryPointUnion_bijective : Function.Bijective (boundaryPointUnion p) := by
  constructor
  · intro x y h
    obtain ⟨⟨a,x⟩,rfl⟩ := (sigmaMk points).surjective x
    obtain ⟨⟨b,y⟩,rfl⟩ := (sigmaMk points).surjective y
    simp only [sigmaMk_mk, ← Scheme.Hom.comp_apply, boundaryPointUnion_ι,
      boundaryPoint_apply] at h
    subst b
    exact congrArg (fun v => sigmaMk points ⟨a, v⟩) (Subsingleton.elim x y)
  · intro z
    refine ⟨Sigma.ι points z (IsLocalRing.closedPoint K), ?_⟩
    rw [← Scheme.Hom.comp_apply, boundaryPointUnion_ι, boundaryPoint_apply]

instance boundaryPointUnion_closed : IsClosedImmersion (boundaryPointUnion p) := by
  letI := finitePoints p
  letI := Fintype.ofFinite Z
  letI : IsProper (boundaryPointUnion p) :=
    Katz.FiniteProperCoproduct.finiteCoproduct_proper points (boundaryPoint p)
      (fun z => inferInstance)
  letI : SurjectiveOnStalks (boundaryPointUnion p) := by
    apply IsZariskiLocalAtSource.of_openCover (P := @SurjectiveOnStalks) (sigmaOpenCover points)
    intro z
    change SurjectiveOnStalks (Sigma.ι points z ≫ boundaryPointUnion p)
    rw [boundaryPointUnion_ι]
    infer_instance
  exact ⟨Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (boundaryPointUnion p).continuous (boundaryPointUnion_bijective p).1 (boundaryPointUnion p).isClosedMap⟩

variable (E : Type) [NormedField E]
local notation "unit" X => SheafOfModules.unit (largeCoefficientRing X E)

def pointUnionHZero :
    (largeCoefficientGlobalCohomology E (∐ points) 0).obj (unit (∐ points)) ≃ₗ[E] (Z → E) := by
  letI := finitePoints p
  letI := Fintype.ofFinite Z
  let e := Katz.FiniteCompact.openCoordinates E points 0 (unit (∐ points))
  exact e.trans (LinearEquiv.piCongrRight (fun z => by
    exact (((largeCoefficientGlobalCohomology E (Spec (.of K)) 0).mapIso
      (coefficientOpenUnitRestrictionIso E (Sigma.ι points z))).toLinearEquiv.trans
      (irreducibleCoefficientUnitHZeroLinearEquiv E (Spec (.of K))))))

theorem pointUnion_positive (n : ℕ) :
    IsZero ((largeCoefficientGlobalCohomology E (∐ points) (n+1)).obj (unit (∐ points))) := by
  letI := finitePoints p
  letI := Fintype.ofFinite Z
  let e := Katz.FiniteCompact.openCoordinates E points (n+1) (unit (∐ points))
  letI (z : Z) : Subsingleton ((largeCoefficientGlobalCohomology E (Spec (.of K)) (n+1)).obj
      ((largeCoefficientOpenRestriction E (Sigma.ι points z)).obj (unit (∐ points)))) :=
    ModuleCat.subsingleton_of_isZero (sepClosedCoefficientGlobalCohomology_isZero K E _ n)
  haveI := e.injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end Katz.FiniteBoundary
