/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleJacobsonClosedModuleGeneralUnit
public import Ladic.CoefficientClosedComparison
public import Ladic.CoefficientBoundaryOpenSections
public import Ladic.CoefficientClosedNeighborhoodVanishing
public import Ladic.SplitCoverModuleExact
public import Ladic.IndEtaleClosedSpecialization

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The canonical boundary comparison is an isomorphism on every split
affine Jacobson neighborhood. Both the quotient projection and the
closed inverse-image unit are the specified geometric maps. -/
theorem largeCoefficientJacobson_boundaryComparison_app_isIso
    (R : Type u) [CommRing R] (I : Ideal R) (A : IndEtaleAlgebra R)
    (hA : HasSplitWeaklyEtaleCovers A.obj)
    (hI : I.map (algebraMap R A.obj) ≤ Ideal.jacobson ⊥)
    (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (M : SheafOfModules.{u + 1} (largeCoefficientRing (Spec (.of R)) K)) :
    IsIso ((((largeCoefficientClosedBoundaryComparison K
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).app M).val.app
        (op ((indEtaleAlgebraSpec R).obj (.op A))))) := by
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let j := (closedImmersionOpenComplement i).ι
  let E := SheafOfModules.evaluation (largeCoefficientRing (Spec (.of R)) K)
    (op ((indEtaleAlgebraSpec R).obj (.op A)))
  have hS := splitCoverModuleEvaluation_shortExact R A hA
    (largeCoefficientRing (Spec (.of R)) K) (largeCoefficientOpenBoundarySequence K j M)
      (largeCoefficientOpenBoundarySequence_shortExact K j M)
  have hzero := largeCoefficientJacobson_openExtension_sections_isZero R I A hI K
    ((largeCoefficientOpenRestriction K j).obj M)
  haveI : IsIso (E.map ((largeCoefficientOpenBoundaryProjection K j).app M)) :=
    hS.isIso_g_iff.mpr hzero
  haveI : IsIso (E.map ((largeCoefficientPullbackAdjunction K i).unit.app M)) :=
    largeCoefficientJacobsonClosed_general_unit_app_isIso R I A hA hI K M
  have hf := congrArg (fun f => E.map f)
    (largeCoefficientDisjointBoundaryComparison_factor K j i
      (closedImmersionOpenComplement_disjoint i) M)
  rw [E.map_comp] at hf
  change E.map ((largeCoefficientOpenBoundaryProjection K j).app M) ≫
    E.map ((largeCoefficientClosedBoundaryComparison K i).app M) =
      E.map ((largeCoefficientPullbackAdjunction K i).unit.app M) at hf
  haveI : IsIso (E.map ((largeCoefficientOpenBoundaryProjection K j).app M) ≫
      E.map ((largeCoefficientClosedBoundaryComparison K i).app M)) := by
    rw [hf]
    infer_instance
  exact (isIso_comp_left_iff
    (E.map ((largeCoefficientOpenBoundaryProjection K j).app M))
    (E.map ((largeCoefficientClosedBoundaryComparison K i).app M))).mp inferInstance

end Ladic
