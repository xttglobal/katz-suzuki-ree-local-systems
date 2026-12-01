/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleAlgebraScalarChange
public import Ladic.IndEtaleAlgebraSpec
public import Ladic.ProetaleCartesianRestriction

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Compose the structure map with the ind-étale affine base map. -/
noncomputable def indEtaleProetaleCompose (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (hB : IsIndEtale R B) :
    (Spec (.of B)).ProEt ⥤ (Spec (.of R)).ProEt :=
  proetaleCompose ((indEtaleAlgebraSpec R).obj (.op ⟨CommAlgCat.of R B, hB⟩)).hom

instance indEtaleProetaleCompose_continuous (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (hB : IsIndEtale R B) :
    (indEtaleProetaleCompose R B hB).IsContinuous
      (ProEt.topology (Spec (.of B))) (ProEt.topology (Spec (.of R))) := by
  unfold indEtaleProetaleCompose
  infer_instance

/-- The scalar-composition square on the underlying affine schemes. -/
theorem commAlgScalarSpec_comp (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (A : CommAlgCat.{u} B) :
    𝟙 (Spec (.of A)) ≫ (Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R B))) =
      Spec.map (CommRingCat.ofHom ((algebraMap B A).comp (algebraMap R B))) := by
  rw [Category.id_comp]
  exact (Scheme.Spec.map_comp (CommRingCat.ofHom (algebraMap B A)).op
    (CommRingCat.ofHom (algebraMap R B)).op).symm

/-- The identity on the underlying affine scheme identifies relative spectra. -/
noncomputable def indEtaleSpecRestrictObjIso (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (hB : IsIndEtale R B)
    (A : (IndEtaleAlgebra B)ᵒᵖ) :
    ((indEtaleAlgebraRestrict R B hB).op ⋙ indEtaleAlgebraSpec R).obj A ≅
      (indEtaleAlgebraSpec B ⋙ indEtaleProetaleCompose R B hB).obj A :=
  MorphismProperty.Over.isoMk (Iso.refl (Spec (.of A.unop.obj)))
    (commAlgScalarSpec_comp R B A.unop.obj)

/-- Relative spectra commute with scalar restriction. -/
noncomputable def indEtaleSpecRestrictIso (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (hB : IsIndEtale R B) :
    (indEtaleAlgebraRestrict R B hB).op ⋙ indEtaleAlgebraSpec R ≅
      indEtaleAlgebraSpec B ⋙ indEtaleProetaleCompose R B hB :=
  NatIso.ofComponents (indEtaleSpecRestrictObjIso R B hB) (by
      intro A A' f
      apply MorphismProperty.Over.Hom.ext
      change Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom) ≫ 𝟙 _ =
        𝟙 _ ≫ Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom)
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Restriction of a pro-étale sheaf to the covering affine scheme. -/
noncomputable def indEtaleProetaleRestriction (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (hB : IsIndEtale R B) :
    Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1)) ⥤
      Sheaf (ProEt.topology (Spec (.of B))) (Type (u + 1)) :=
  (indEtaleProetaleCompose R B hB).sheafPushforwardContinuous (Type (u + 1)) _ _

/-- Its affine section functor is scalar restriction of the original
affine section functor. -/
noncomputable def indEtaleProetaleRestrictionAffineIso (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (hB : IsIndEtale R B)
    (T : Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1))) :
    (indEtaleAlgebraSpec B).rightOp ⋙ ((indEtaleProetaleRestriction R B hB).obj T).obj ≅
      indEtaleAlgebraRestrict R B hB ⋙ (indEtaleAlgebraSpec R).rightOp ⋙ T.obj :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (opOp (IndEtaleAlgebra B))
      (NatIso.op (indEtaleSpecRestrictIso R B hB))) T.obj

end Ladic
