/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleCoefficientBaseChangeMap
public import Ladic.JacobsonClosedPullbackUnit
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Colimits

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Restriction of geometric coefficient modules to the dense ind-etale
affine site, with the identity map on restricted scalars. -/
noncomputable def indEtaleCoefficientModuleRestriction (R : Type u) [CommRing R]
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] :
    SheafOfModules.{u + 1} (coefficientRing (Spec (.of R)) K) ⥤
      SheafOfModules.{u + 1} (indEtaleCoefficientRing R K) := by
  haveI : (indEtaleAlgebraSpec R).IsContinuous
      (indEtaleAlgebraTopology R) (ProEt.topology (Spec (.of R))) := by
    unfold indEtaleAlgebraTopology
    infer_instance
  exact SheafOfModules.pushforward (F := indEtaleAlgebraSpec R)
    (𝟙 (indEtaleCoefficientRing R K))

/-- Additive sheafification has the same pointwise invertibility as
underlying-set sheafification, with the units identified. -/
theorem abelian_toSheafify_isIso_of_underlying
    {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
    (P : Cᵒᵖ ⥤ Ab.{u + 1}) (U : Cᵒᵖ)
    [IsIso ((toSheafify J (P ⋙ forget Ab.{u + 1})).app U)] :
    IsIso ((toSheafify J P).app U) := by
  let H := forget Ab.{u + 1}
  let e := sheafifyComposeIso J H P
  have h := NatTrans.congr_app (sheafComposeIso_inv_fac J H P) U
  change H.map ((toSheafify J P).app U) ≫ e.inv.app U =
    (toSheafify J (P ⋙ H)).app U at h
  haveI : IsIso (H.map ((toSheafify J P).app U) ≫ e.inv.app U) := h.symm ▸ inferInstance
  haveI : IsIso (H.map ((toSheafify J P).app U)) :=
    (isIso_comp_right_iff (H.map ((toSheafify J P).app U)) (e.inv.app U)).mp inferInstance
  exact (isIso_iff_of_reflects_iso _ H).mp inferInstance

/-- Canonical coefficient-module inverse-image unit on the affine site,
for a Jacobson closed subscheme of a split ring. The input module is the
restriction of a geometric module, with T1 continuous scalars. -/
theorem indEtaleJacobsonModule_unit_app_isIso
    (R : Type u) [CommRing R] (hR : HasSplitWeaklyEtaleCovers R)
    (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (M : SheafOfModules.{u + 1} (coefficientRing (Spec (.of R)) K)) :
    IsIso ((((indEtaleHenselizationModuleAdjunction R I K).unit.app
      ((indEtaleCoefficientModuleRestriction R K).obj M)).val.app
        (op (.op (indEtaleSelf R))))) := by
  let A := indEtaleSelf R
  let B := (indEtaleBaseChangeFunctor R (R ⧸ I)).obj A
  let M' := (indEtaleCoefficientModuleRestriction R K).obj M
  let P := (indEtaleHenselization R (R ⧸ I)).op.op ⋙ M'.val.presheaf
  let F := (sheafCompose (ProEt.topology (Spec (.of R))) (forget Ab.{u + 1})).obj
    ((SheafOfModules.toSheaf (coefficientRing (Spec (.of R)) K)).obj M)
  have hB : HasSplitWeaklyEtaleCovers B.obj :=
    splitWeaklyEtaleCovers_of_ringEquiv
      (Algebra.TensorProduct.rid R (R ⧸ I) (R ⧸ I)).symm.toRingEquiv
      (splitCovers_quotient_of_le_jacobson R hR I hI)
  haveI : IsIso ((toSheafify (indEtaleAlgebraTopology (R ⧸ I))
      (P ⋙ forget Ab.{u + 1})).app (op (.op B))) := by
    apply (isIso_iff_bijective _).mpr
    exact henselizationAffinePresheaf_toSheafify_bijective R (R ⧸ I) F B hB
  haveI : IsIso ((toSheafify (indEtaleAlgebraTopology (R ⧸ I)) P).app (op (.op B))) :=
    abelian_toSheafify_isIso_of_underlying _ P _
  haveI := jacobsonClosedNeighborhood_unit_isIso R hR I hI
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
