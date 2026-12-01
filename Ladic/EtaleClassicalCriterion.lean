/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleInverseImageFullyFaithful
public import Ladic.EtalePresentationContinuity

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Over an affine base, classical pro-étale sheaves are exactly those
satisfying the canonical filtered étale presentation formula: BS 5.1.2. -/
theorem etaleInverseImage_essImage_iff_presentationContinuous
    (R : Type u) [CommRing R]
    (T : Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1))) :
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage T ↔
    EtalePresentationContinuous R ((indEtaleAlgebraSpec R).rightOp ⋙ T.obj) := by
  let F := indEtaleAlgebraSpec R
  let H := etaleToIndEtale R
  let I := indEtaleAlgebraInclusion R
  let W := (Functor.whiskeringLeft _ _ (Type (u + 1))).obj (unopUnop (IndEtaleAlgebra R))
  let L := (etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
    (smallEtaleTopology _) (ProEt.topology _)
  let G := (etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u + 1))
    (smallEtaleTopology _) (ProEt.topology _)
  constructor
  · rintro ⟨S, ⟨e⟩⟩
    let Q := I ⋙ (etaleAlgebraInclusion R).leftKanExtension (etaleAffinePresheaf R S)
    let a : F.rightOp ⋙ (L.obj S).obj ≅ Q :=
      W.preimageIso (X := F.rightOp ⋙ (L.obj S).obj) (Y := Q)
        (etaleInverseImageAffineIso R S)
    let b : F.rightOp ⋙ (L.obj S).obj ≅ F.rightOp ⋙ T.obj :=
      Functor.isoWhiskerLeft F.rightOp
        ((sheafToPresheaf (ProEt.topology _) (Type (u + 1))).mapIso e)
    exact @EtalePresentationContinuous.of_iso R _ Q (F.rightOp ⋙ T.obj) (a.symm ≪≫ b)
      (@etaleKan_presentationContinuous R _ (etaleAffinePresheaf R S))
  · intro h
    let S := G.obj T
    let P := F.rightOp ⋙ T.obj
    let Q := I ⋙ (etaleAlgebraInclusion R).leftKanExtension (H ⋙ P)
    let β : Q ⟶ P := Q.descOfIsLeftKanExtension (etaleIndKanUnit R (H ⋙ P)) P (𝟙 _)
    haveI : IsIso β := etaleKan_desc_isIso_of_presentationContinuous R P h
    let a : etaleKanIndAlgebraSheaf R S ≅ (indEtaleAlgebraSheafEquiv R).inverse.obj T :=
      ObjectProperty.isoMk _ (Functor.isoWhiskerLeft (unopUnop (IndEtaleAlgebra R)) (asIso β))
    let b : etaleKanProetaleSheaf R S ≅ T :=
      (indEtaleAlgebraSheafEquiv R).functor.mapIso a ≪≫
        (indEtaleAlgebraSheafEquiv R).counitIso.app T
    exact ⟨S, ⟨(etaleKanInverseImageIso R S).symm ≪≫ b⟩⟩

end Ladic
