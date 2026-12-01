/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtalePresentationFinal
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The pointwise presheaf extension from étale R-algebras, evaluated on
a filtered étale presentation, is its stage colimit. This is the
presheaf input to BS Lemma 5.1.1; the sheaf condition is a separate
assertion. -/
noncomputable def etalePresentationKanIso (R : Type u) [CommRing R]
    {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ EtaleAlgebra R}
    (c : Cocone (F ⋙ etaleAlgebraInclusion R)) (hc : IsColimit c)
    (P : EtaleAlgebra R ⥤ Type (u + 1)) :
    colimit (F ⋙ P) ≅ ((etaleAlgebraInclusion R).leftKanExtension P).obj c.pt := by
  haveI := etalePresentationToNeighborhood_final R c hc
  exact Functor.Final.colimitIso (etalePresentationToNeighborhood R c)
      (CostructuredArrow.proj (etaleAlgebraInclusion R) c.pt ⋙ P) ≪≫
    ((etaleAlgebraInclusion R).leftKanExtensionObjIsoColimit P c.pt).symm

/-- The presheaf formula identifies stage sections with the canonical
unit followed by the map along that stage's structure morphism. -/
theorem etalePresentationKanIso_ι (R : Type u) [CommRing R]
    {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ EtaleAlgebra R}
    (c : Cocone (F ⋙ etaleAlgebraInclusion R)) (hc : IsColimit c)
    (P : EtaleAlgebra R ⥤ Type (u + 1)) (j : J) :
    colimit.ι (F ⋙ P) j ≫ (etalePresentationKanIso R c hc P).hom =
      ((etaleAlgebraInclusion R).leftKanExtensionUnit P).app (F.obj j) ≫
        ((etaleAlgebraInclusion R).leftKanExtension P).map (c.ι.app j) := by
  haveI := etalePresentationToNeighborhood_final R c hc
  let K := etalePresentationToNeighborhood R c
  let Q := CostructuredArrow.proj (etaleAlgebraInclusion R) c.pt ⋙ P
  change colimit.ι (K ⋙ Q) j ≫ (Functor.Final.colimitIso K Q).hom ≫
    ((etaleAlgebraInclusion R).leftKanExtensionObjIsoColimit P c.pt).inv = _
  rw [Functor.Final.ι_colimitIso_hom_assoc]
  exact Functor.ι_leftKanExtensionObjIsoColimit_inv (etaleAlgebraInclusion R) P c.pt (K.obj j)

end Ladic
