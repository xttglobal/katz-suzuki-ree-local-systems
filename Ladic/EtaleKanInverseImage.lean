/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleIndKanExtension
public import Ladic.EtaleAffineDense
public import Ladic.EtaleProetaleSite
public import Mathlib.CategoryTheory.Yoneda

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Maps from the constructed pro-étale Kan sheaf have the inverse-image
universal property, through affine restriction and Kan extension. -/
noncomputable def etaleKanProetaleHomEquiv (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1)))
    (T : Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1))) :
    (etaleKanProetaleSheaf R S ⟶ T) ≃
      (S ⟶ ((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u + 1))
        (smallEtaleTopology _) (ProEt.topology _)).obj T) := by
  let E := etaleAlgebraSpec R
  let F := indEtaleAlgebraSpec R
  let H := etaleToIndEtale R
  let P := etaleAffinePresheaf R S
  let Q := indEtaleAlgebraInclusion R ⋙ (etaleAlgebraInclusion R).leftKanExtension P
  let T' := F.rightOp ⋙ T.obj
  let W := (Functor.whiskeringLeft _ _ (Type (u + 1))).obj (unopUnop (IndEtaleAlgebra R))
  let V := (Functor.whiskeringLeft _ _ (Type (u + 1))).obj (unopUnop (EtaleAlgebra R))
  let U := ((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u + 1))
    (smallEtaleTopology _) (ProEt.topology _)).obj T
  let e₁ := (indEtaleAlgebraSheafEquiv R).toAdjunction.homEquiv
    (etaleKanIndAlgebraSheaf R S) T
  let e₂ : (etaleKanIndAlgebraSheaf R S ⟶ (indEtaleAlgebraSheafEquiv R).inverse.obj T) ≃
      (unopUnop (IndEtaleAlgebra R) ⋙ Q ⟶ F.op ⋙ T.obj) :=
    (fullyFaithfulSheafToPresheaf _ _).homEquiv
  let e₃ : (unopUnop (IndEtaleAlgebra R) ⋙ Q ⟶ F.op ⋙ T.obj) ≃ (Q ⟶ T') :=
    ((Functor.FullyFaithful.ofFullyFaithful W).homEquiv (X := Q) (Y := T')).symm
  let e₄ : (Q ⟶ T') ≃ (P ⟶ H ⋙ T') :=
    Q.homEquivOfIsLeftKanExtension (etaleIndKanUnit R P) T'
  let e₅ : (P ⟶ H ⋙ T') ≃ (E.op ⋙ S.obj ⟶ E.op ⋙ U.obj) :=
    (Functor.FullyFaithful.ofFullyFaithful V).homEquiv
  let e₆ : (E.op ⋙ S.obj ⟶ E.op ⋙ U.obj) ≃ (S.obj ⟶ U.obj) :=
    Functor.IsCoverDense.restrictHomEquivHom
  let e₇ : (S.obj ⟶ U.obj) ≃ (S ⟶ U) :=
    ((fullyFaithfulSheafToPresheaf _ _).homEquiv (X := S) (Y := U)).symm
  exact e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans (e₆.trans e₇)))))

end Ladic
