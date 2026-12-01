/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleJacobsonModuleUnit
public import Ladic.JacobsonClosedNeighborhoodGeneralUnit

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The affine module unit is invertible on every split ind-etale object
whose closed fiber is Jacobson, without changing the base scheme. -/
theorem indEtaleJacobsonModule_general_unit_app_isIso
    (R : Type u) [CommRing R] (I : Ideal R) (A : IndEtaleAlgebra R)
    (hA : HasSplitWeaklyEtaleCovers A.obj)
    (hI : I.map (algebraMap R A.obj) ≤ Ideal.jacobson ⊥)
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (M : SheafOfModules.{u + 1} (coefficientRing (Spec (.of R)) K)) :
    IsIso ((((indEtaleHenselizationModuleAdjunction R I K).unit.app
      ((indEtaleCoefficientModuleRestriction R K).obj M)).val.app
        (op (.op A)))) := by
  let B := (indEtaleBaseChangeFunctor R (R ⧸ I)).obj A
  let M' := (indEtaleCoefficientModuleRestriction R K).obj M
  let P := (indEtaleHenselization R (R ⧸ I)).op.op ⋙ M'.val.presheaf
  let F := (sheafCompose (ProEt.topology (Spec (.of R))) (forget Ab.{u + 1})).obj
    ((SheafOfModules.toSheaf (coefficientRing (Spec (.of R)) K)).obj M)
  have hB : HasSplitWeaklyEtaleCovers B.obj :=
    splitWeaklyEtaleCovers_of_ringEquiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A.obj I).toRingEquiv
      (splitCovers_quotient_of_le_jacobson A.obj hA
        (I.map (algebraMap R A.obj)) hI)
  haveI : IsIso ((toSheafify (indEtaleAlgebraTopology (R ⧸ I))
      (P ⋙ forget Ab.{u + 1})).app (op (.op B))) := by
    apply (isIso_iff_bijective _).mpr
    exact henselizationAffinePresheaf_toSheafify_bijective R (R ⧸ I) F B hB
  haveI : IsIso ((toSheafify (indEtaleAlgebraTopology (R ⧸ I)) P).app (op (.op B))) :=
    abelian_toSheafify_isIso_of_underlying _ P _
  haveI := jacobsonClosedNeighborhood_general_unit_isIso R I A hA hI
  let η := ((indEtaleHenselizationModuleAdjunction R I K).unit.app M').val
  have hu := NatTrans.congr_app
    (ringedAdjointSheafAdjunction_unit_forget
      (indEtaleHenselizationAdjunction R (R ⧸ I)).op
      (indEtaleCoefficientRing R K) (indEtaleCoefficientRing (R ⧸ I) K)
      (indEtaleHenselizationCoefficientMap R I K) M') (op (.op A))
  rw [Adjunction.comp_unit_app] at hu
  change ((PresheafOfModules.toPresheaf (indEtaleCoefficientRing R K).obj).map η).app
      (op (.op A)) =
    M'.val.presheaf.map ((indEtaleHenselizationAdjunction R (R ⧸ I)).unit.app A).op.op ≫
      (toSheafify (indEtaleAlgebraTopology (R ⧸ I)) P).app (op (.op B)) at hu
  haveI : IsIso (((PresheafOfModules.toPresheaf (indEtaleCoefficientRing R K).obj).map η).app
      (op (.op A))) := by
    rw [hu]
    infer_instance
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ConcreteCategory.bijective_of_isIso
    (((PresheafOfModules.toPresheaf (indEtaleCoefficientRing R K).obj).map η).app (op (.op A)))

end Ladic
