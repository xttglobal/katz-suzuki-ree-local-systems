/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleKanInverseImage

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

theorem etaleKanProetaleHomEquiv_naturality (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1)))
    {T T' : Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1))}
    (f : etaleKanProetaleSheaf R S ⟶ T) (g : T ⟶ T') :
    etaleKanProetaleHomEquiv R S T' (f ≫ g) =
      etaleKanProetaleHomEquiv R S T f ≫
        ((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u + 1))
          (smallEtaleTopology _) (ProEt.topology _)).map g := by
  let E := etaleAlgebraSpec R
  let F := indEtaleAlgebraSpec R
  let H := etaleToIndEtale R
  let P := etaleAffinePresheaf R S
  let Q := indEtaleAlgebraInclusion R ⋙ (etaleAlgebraInclusion R).leftKanExtension P
  let W := (Functor.whiskeringLeft _ _ (Type (u + 1))).obj (unopUnop (IndEtaleAlgebra R))
  let V := (Functor.whiskeringLeft _ _ (Type (u + 1))).obj (unopUnop (EtaleAlgebra R))
  let A := (indEtaleAlgebraSheafEquiv R).toAdjunction
  let B := etaleKanIndAlgebraSheaf R S
  let η := etaleIndKanUnit R P
  let G := (etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u + 1))
    (smallEtaleTopology _) (ProEt.topology _)
  let a (T : Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1)))
      (k : etaleKanProetaleSheaf R S ⟶ T) : Q ⟶ F.rightOp ⋙ T.obj :=
    W.preimage (X := Q) (Y := F.rightOp ⋙ T.obj) ((A.homEquiv B T) k).hom
  have ha : a T' (f ≫ g) = a T f ≫ Functor.whiskerLeft F.rightOp g.hom := by
    have h := congrArg
      (fun k : B ⟶ (indEtaleAlgebraSheafEquiv R).inverse.obj T' =>
        W.preimage (X := Q) (Y := F.rightOp ⋙ T'.obj) k.hom)
      (A.homEquiv_naturality_right (X := B) f g)
    refine h.trans ?_
    change W.preimage (X := Q) (Y := F.rightOp ⋙ T'.obj)
      (((A.homEquiv B T) f).hom ≫ W.map (Functor.whiskerLeft F.rightOp g.hom)) = _
    exact (Functor.preimage_comp (F := W) (X := Q)
      (Y := F.rightOp ⋙ T.obj) (Z := F.rightOp ⋙ T'.obj)
      ((A.homEquiv B T) f).hom (W.map (Functor.whiskerLeft F.rightOp g.hom))).trans
        (congrArg (fun k : F.rightOp ⋙ T.obj ⟶ F.rightOp ⋙ T'.obj => a T f ≫ k)
          (Functor.preimage_map (F := W) (Functor.whiskerLeft F.rightOp g.hom)))
  have hv : V.map (η ≫ Functor.whiskerLeft H (a T' (f ≫ g))) =
      V.map (η ≫ Functor.whiskerLeft H (a T f)) ≫
        Functor.whiskerLeft E.op (G.map g).hom := by
    rw [ha, Functor.whiskerLeft_comp, ← Category.assoc, Functor.map_comp]
    rfl
  apply ObjectProperty.hom_ext
  change Functor.IsCoverDense.restrictHomEquivHom (G := E) (ℱ := S.obj) (ℱ' := G.obj T')
      (V.map (η ≫ Functor.whiskerLeft H (a T' (f ≫ g)))) =
    Functor.IsCoverDense.restrictHomEquivHom (G := E) (ℱ := S.obj) (ℱ' := G.obj T)
      (V.map (η ≫ Functor.whiskerLeft H (a T f))) ≫ (G.map g).hom
  exact (congrArg (Functor.IsCoverDense.restrictHomEquivHom
      (G := E) (ℱ := S.obj) (ℱ' := G.obj T')) hv).trans
    (Functor.IsCoverDense.restrictHomEquivHom_naturality_right
      (G := E) (ℱ := S.obj) (ℱ' := G.obj T) (𝒢' := G.obj T')
      (V.map (η ≫ Functor.whiskerLeft H (a T f))) (G.map g))

/-- The constructed sheaf corepresents the inverse-image Hom functor. -/
noncomputable def etaleKanProetaleCorepresentableBy (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1))) :
    (((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)) ⋙ coyoneda.obj (.op S)).CorepresentableBy
        (etaleKanProetaleSheaf R S) where
  homEquiv := etaleKanProetaleHomEquiv R S _
  homEquiv_comp g f := etaleKanProetaleHomEquiv_naturality R S f g

/-- Identification with Mathlib's inverse-image functor, by the proved
universal property and uniqueness of corepresenting objects. -/
noncomputable def etaleKanInverseImageIso (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1))) :
    etaleKanProetaleSheaf R S ≅
      ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
        (smallEtaleTopology _) (ProEt.topology _)).obj S :=
  (etaleKanProetaleCorepresentableBy R S).uniqueUpToIso
    ((Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
      (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)).corepresentableBy S)

/-- Restriction of the inverse image to the ind-étale affine site is the
original Kan presheaf, with its section types and maps. -/
noncomputable def etaleInverseImageAffineIso (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1))) :
    (indEtaleAlgebraSpec R).op ⋙
      (((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
        (smallEtaleTopology _) (ProEt.topology _)).obj S).obj ≅
      etaleKanIndAlgebraPresheaf R S :=
  (sheafToPresheaf (indEtaleAlgebraTopology R) (Type (u + 1))).mapIso
    ((indEtaleAlgebraSheafEquiv R).inverse.mapIso (etaleKanInverseImageIso R S).symm ≪≫
      ((indEtaleAlgebraSheafEquiv R).unitIso.app (etaleKanIndAlgebraSheaf R S)).symm)

/-- The filtered-presentation formula for the inverse image over an
affine base, the formula in BS Lemma 5.1.1. -/
noncomputable def etaleInverseImagePresentationIso (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1)))
    (B : IndEtaleAlgebra R) {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ EtaleAlgebra R}
    (ι : F ⋙ etaleAlgebraInclusion R ⟶ (Functor.const J).obj B.obj)
    (hc : IsColimit (Cocone.mk B.obj ι)) :
    colimit (F ⋙ etaleAffinePresheaf R S) ≅
      (((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
        (smallEtaleTopology _) (ProEt.topology _)).obj S).obj.obj
          (.op ((indEtaleAlgebraSpec R).obj (.op B))) :=
  etalePresentationKanIso R (Cocone.mk B.obj ι) hc (etaleAffinePresheaf R S) ≪≫
    ((etaleInverseImageAffineIso R S).app (.op (.op B))).symm

end Ladic
