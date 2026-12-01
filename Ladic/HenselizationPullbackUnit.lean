/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselizationSheafPullback

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The explicit adjunction unit is the neighborhood-unit map followed by
the sheafification unit. This retains the canonical map needed for
closed-complement localization. -/
theorem indEtaleHenselizationSheafAdjunction_unit_app_app (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S]
    (F : Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1))) (A : IndEtaleAlgebra R) :
    (((indEtaleHenselizationSheafAdjunction R S).unit.app
      ((indEtaleAlgebraSheafEquiv R).inverse.obj F)).hom.app (op (.op A))) =
    ((indEtaleAlgebraSheafEquiv R).inverse.obj F).obj.map
        ((indEtaleHenselizationAdjunction R S).unit.app A).op.op ≫
      (toSheafify (indEtaleAlgebraTopology S) (henselizationAffinePresheaf R S F)).app
        (op (.op ((indEtaleBaseChangeFunctor R S).obj A))) := by
  change ((sheafToPresheaf (indEtaleAlgebraTopology R) (Type (u + 1))).map
    ((indEtaleHenselizationSheafAdjunction R S).unit.app
      ((indEtaleAlgebraSheafEquiv R).inverse.obj F))).app (op (.op A)) = _
  rw [indEtaleHenselizationSheafAdjunction, Adjunction.map_restrictFullyFaithful_unit_app]
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.map_id, Category.comp_id]
  rw [Adjunction.comp_unit_app]
  rfl

/-- Canonical inverse-image unit components are invertible when the
neighborhood unit is invertible and the closed affine object splits covers. -/
theorem indEtalePullback_unit_app_isIso (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S]
    (F : Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1))) (A : IndEtaleAlgebra R)
    [IsIso ((indEtaleHenselizationAdjunction R S).unit.app A)]
    (hB : HasSplitWeaklyEtaleCovers ((indEtaleBaseChangeFunctor R S).obj A).obj) :
    IsIso ((((indEtaleBaseChangeFunctor R S).op.sheafAdjunctionContinuous (Type (u + 1))
      (indEtaleAlgebraTopology R) (indEtaleAlgebraTopology S)).unit.app
        ((indEtaleAlgebraSheafEquiv R).inverse.obj F)).hom.app (op (.op A))) := by
  let F' := (indEtaleAlgebraSheafEquiv R).inverse.obj F
  haveI : IsIso ((toSheafify (indEtaleAlgebraTopology S)
      (henselizationAffinePresheaf R S F)).app
        (op (.op ((indEtaleBaseChangeFunctor R S).obj A)))) :=
    (isIso_iff_bijective _).mpr (henselizationAffinePresheaf_toSheafify_bijective R S F _ hB)
  haveI : IsIso (((indEtaleHenselizationSheafAdjunction R S).unit.app F').hom.app (op (.op A))) := by
    rw [indEtaleHenselizationSheafAdjunction_unit_app_app]
    infer_instance
  let e := ((sheafToPresheaf (indEtaleAlgebraTopology R) (Type (u + 1))).mapIso
    (((indEtaleBaseChangeFunctor R S).op.sheafPushforwardContinuous (Type (u + 1))
      (indEtaleAlgebraTopology R) (indEtaleAlgebraTopology S)).mapIso
        ((indEtaleHenselizationSheafPullbackIso R S).app F'))).app (op (.op A))
  have h := congrArg (fun f => f.hom.app (op (.op A)))
    (Adjunction.unit_leftAdjointUniq_hom_app (indEtaleHenselizationSheafAdjunction R S)
      ((indEtaleBaseChangeFunctor R S).op.sheafAdjunctionContinuous (Type (u + 1))
        (indEtaleAlgebraTopology R) (indEtaleAlgebraTopology S)) F')
  rw [← h]
  change IsIso (((indEtaleHenselizationSheafAdjunction R S).unit.app F').hom.app (op (.op A)) ≫ e.hom)
  infer_instance

end Ladic
