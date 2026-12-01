/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleAlgebraTopology
public import Ladic.EtaleKanArbitraryZariski
public import Ladic.IndEtaleEvaluationSection

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The ambient pushout stays inside the ind-étale full subcategory. -/
theorem indEtale_pushout (R : Type u) [CommRing R]
    {A B C : IndEtaleAlgebra R} (f : A ⟶ B) (g : A ⟶ C) :
    IsIndEtale R (pushout f.hom g.hom : CommAlgCat R) := by
  let T : CommAlgCat R := pushout f.hom g.hom
  let ev := etaleNeighborhoodEvaluation R T
  obtain ⟨b, hb⟩ := (indEtaleNeighborhoodEvaluation_bijective R T B.obj B.property).surjective
    (pushout.inl f.hom g.hom)
  obtain ⟨c, hc⟩ := (indEtaleNeighborhoodEvaluation_bijective R T C.obj C.property).surjective
    (pushout.inr f.hom g.hom)
  change b ≫ ev = pushout.inl f.hom g.hom at hb
  change c ≫ ev = pushout.inr f.hom g.hom at hc
  have w : f.hom ≫ b = g.hom ≫ c := by
    apply (indEtaleNeighborhoodEvaluation_bijective R T A.obj A.property).injective
    change (f.hom ≫ b) ≫ ev = (g.hom ≫ c) ≫ ev
    rw [Category.assoc, Category.assoc, hb, hc]
    exact pushout.condition
  let d := pushout.desc b c w
  have hd : d ≫ ev = 𝟙 T := by
    apply pushout.hom_ext
    · dsimp [d, T]
      rw [← Category.assoc, pushout.inl_desc, Category.comp_id]
      exact hb
    · dsimp [d, T]
      rw [← Category.assoc, pushout.inr_desc, Category.comp_id]
      exact hc
  exact indEtale_of_evaluation_section R T d.hom (congrArg CommAlgCat.Hom.hom hd)

/-- The affine extension restricted to the algebraic affine site. -/
noncomputable def etaleKanIndAlgebraPresheaf (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1))) :
    ((IndEtaleAlgebra R)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1) :=
  unopUnop (IndEtaleAlgebra R) ⋙ indEtaleAlgebraInclusion R ⋙
    (etaleAlgebraInclusion R).leftKanExtension (etaleAffinePresheaf R S)

/-- Zariski descent holds on the ind-étale algebra subcategory:
compatibility is tested there, using its ind-étale overlaps. -/
theorem etaleKanIndAlgebra_zariski_isSheafFor (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1)))
    {A : IndEtaleAlgebra R} {K : Type u} (B : K → IndEtaleAlgebra R)
    (f : ∀ k, A ⟶ B k)
    (hc : Presieve.ofArrows (fun k => Spec (.of (B k).obj))
      (fun k => Spec.map (CommRingCat.ofHom (f k).hom.hom.toRingHom)) ∈
        zariskiPrecoverage (Spec (.of A.obj))) :
    Presieve.IsSheafFor (etaleKanIndAlgebraPresheaf R S)
      (Presieve.ofArrows (fun k => Opposite.op (B k)) (fun k => (f k).op)) := by
  apply (Presieve.isSheafFor_arrows_iff _ _).mpr
  intro x hx
  apply (familyCechCone_isLimit_iff_unique _ (fun k => (f k).hom)).mp
    ⟨etaleKan_indEtale_zariski_isLimit R S A.obj A.property
      (fun k => (B k).obj) (fun k => (f k).hom) hc⟩ x
  intro i j
  let D : IndEtaleAlgebra R :=
    ⟨pushout (f i).hom (f j).hom, indEtale_pushout R (f i) (f j)⟩
  let l : B i ⟶ D := ObjectProperty.homMk (pushout.inl (f i).hom (f j).hom)
  let r : B j ⟶ D := ObjectProperty.homMk (pushout.inr (f i).hom (f j).hom)
  exact hx i j (.op D) l.op r.op
    (congrArg Quiver.Hom.op (ObjectProperty.hom_ext _
      (pushout.condition (f := (f i).hom) (g := (f j).hom))))

end Ladic
