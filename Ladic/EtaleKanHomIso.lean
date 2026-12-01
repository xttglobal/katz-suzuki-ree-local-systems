/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleIndKanUnitIso
public import Ladic.EtaleKanInverseImageUniversal

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The inverse-image Hom comparison takes an isomorphism from the
constructed sheaf to an isomorphism on the étale site. -/
theorem etaleKanProetaleHomEquiv_isIso (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1)))
    (T : Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1)))
    (f : etaleKanProetaleSheaf R S ⟶ T) [IsIso f] :
    IsIso (etaleKanProetaleHomEquiv R S T f) := by
  let E := etaleAlgebraSpec R
  let F := indEtaleAlgebraSpec R
  let H := etaleToIndEtale R
  let P := etaleAffinePresheaf R S
  let Q := indEtaleAlgebraInclusion R ⋙ (etaleAlgebraInclusion R).leftKanExtension P
  let W := (Functor.whiskeringLeft _ _ (Type (u + 1))).obj (unopUnop (IndEtaleAlgebra R))
  let V := (Functor.whiskeringLeft _ _ (Type (u + 1))).obj (unopUnop (EtaleAlgebra R))
  let A := (indEtaleAlgebraSheafEquiv R).toAdjunction
  let B := etaleKanIndAlgebraSheaf R S
  let G := (etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u + 1))
    (smallEtaleTopology _) (ProEt.topology _)
  let b : B ⟶ (indEtaleAlgebraSheafEquiv R).inverse.obj T := (A.homEquiv B T) f
  haveI : IsIso b := by
    change IsIso (A.homEquiv B T f)
    rw [Adjunction.homEquiv_unit]
    infer_instance
  haveI : IsIso b.hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf (indEtaleAlgebraTopology R) _).map b))
  let a : Q ⟶ F.rightOp ⋙ T.obj := W.preimage (X := Q) (Y := F.rightOp ⋙ T.obj) b.hom
  haveI : IsIso a :=
    (W.preimageIso (X := Q) (Y := F.rightOp ⋙ T.obj) (asIso b.hom)).isIso_hom
  let c : E.op ⋙ S.obj ⟶ E.op ⋙ (G.obj T).obj :=
    V.map (etaleIndKanUnit R P ≫ Functor.whiskerLeft H a)
  haveI : IsIso c := by dsimp only [c]; infer_instance
  apply Functor.IsCoverDense.iso_of_restrict_iso (G := E)
  have h : Functor.whiskerLeft E.op (etaleKanProetaleHomEquiv R S T f).hom = c := by
    change (Functor.IsCoverDense.restrictHomEquivHom
      (G := E) (ℱ := S.obj) (ℱ' := G.obj T)).symm
        (Functor.IsCoverDense.restrictHomEquivHom
          (G := E) (ℱ := S.obj) (ℱ' := G.obj T) c) = c
    exact Equiv.symm_apply_apply _ c
  rw [h]
  infer_instance

end Ladic
