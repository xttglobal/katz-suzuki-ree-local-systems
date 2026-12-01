/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleHenselization
public import Ladic.IndEtaleAlgebraTopology
public import Ladic.ProetaleBaseChange

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem indEtaleSpecBaseChange_isPullback (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] (A : IndEtaleAlgebra R) :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : A.obj →ₐ[R] S ⊗[R] A.obj).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] A.obj))))
      (Spec.map (CommRingCat.ofHom (algebraMap R A.obj)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Scheme.Spec.map_isPullback (CommRingCat.isPushout_tensorProduct R S A.obj).op

noncomputable def indEtaleSpecBaseChangeObjIso (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] (A : (IndEtaleAlgebra R)ᵒᵖ) :
    (((indEtaleBaseChangeFunctor R S).op ⋙ indEtaleAlgebraSpec S).obj A) ≅
      ((indEtaleAlgebraSpec R ⋙
        proetaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj A) :=
  MorphismProperty.Over.isoMk (indEtaleSpecBaseChange_isPullback R S A.unop).isoPullback
    (indEtaleSpecBaseChange_isPullback R S A.unop).isoPullback_hom_snd

/-- The tensor-product affine base change agrees naturally with base
change on the small geometric pro-étale sites. -/
noncomputable def indEtaleSpecBaseChangeIso (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] :
    (indEtaleBaseChangeFunctor R S).op ⋙ indEtaleAlgebraSpec S ≅
      indEtaleAlgebraSpec R ⋙
        proetaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  NatIso.ofComponents (indEtaleSpecBaseChangeObjIso R S) (by
    intro A B f
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · change (Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.map (AlgHom.id S S) f.unop.hom.hom).toRingHom) ≫
        (indEtaleSpecBaseChange_isPullback R S B.unop).isoPullback.hom) ≫
          pullback.fst _ _ = _
      rw [Category.assoc, IsPullback.isoPullback_hom_fst]
      change _ = ((indEtaleSpecBaseChange_isPullback R S A.unop).isoPullback.hom ≫
        ((indEtaleAlgebraSpec R ⋙ proetaleBaseChange
          (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map f).left) ≫ pullback.fst _ _
      have hn := (proetaleBaseChangeProjection
        (Spec.map (CommRingCat.ofHom (algebraMap R S)))).naturality ((indEtaleAlgebraSpec R).map f)
      change ((indEtaleAlgebraSpec R ⋙ proetaleBaseChange
        (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map f).left ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom) at hn
      have hpA : (indEtaleSpecBaseChange_isPullback R S A.unop).isoPullback.hom ≫
          pullback.fst ((indEtaleAlgebraSpec R).obj A).hom
            (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
          Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight : A.unop.obj →ₐ[R] S ⊗[R] A.unop.obj).toRingHom) :=
        (indEtaleSpecBaseChange_isPullback R S A.unop).isoPullback_hom_fst
      rw [Category.assoc, hn, ← Category.assoc, hpA]
      erw [← Scheme.Spec.map_comp, ← Scheme.Spec.map_comp]
      congr 1
    · change ((((indEtaleBaseChangeFunctor R S).op ⋙ indEtaleAlgebraSpec S).map f).left ≫
        (indEtaleSpecBaseChange_isPullback R S B.unop).isoPullback.hom) ≫ pullback.snd _ _ =
          ((indEtaleSpecBaseChange_isPullback R S A.unop).isoPullback.hom ≫
            ((indEtaleAlgebraSpec R ⋙ proetaleBaseChange
              (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map f).left) ≫ pullback.snd _ _
      rw [Category.assoc, IsPullback.isoPullback_hom_snd, Category.assoc]
      have hn : ((indEtaleAlgebraSpec R ⋙ proetaleBaseChange
          (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map f).left ≫
            pullback.snd ((indEtaleAlgebraSpec R).obj B).hom
              (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
            pullback.snd ((indEtaleAlgebraSpec R).obj A).hom
              (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
        MorphismProperty.Over.w
          ((indEtaleAlgebraSpec R ⋙ proetaleBaseChange
            (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map f)
      have hpA : (indEtaleSpecBaseChange_isPullback R S A.unop).isoPullback.hom ≫
          pullback.snd ((indEtaleAlgebraSpec R).obj A).hom
            (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
          Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] A.unop.obj))) :=
        (indEtaleSpecBaseChange_isPullback R S A.unop).isoPullback_hom_snd
      rw [hn, hpA]
      exact MorphismProperty.Over.w
        (((indEtaleBaseChangeFunctor R S).op ⋙ indEtaleAlgebraSpec S).map f))

instance indEtaleBaseChangeFunctor_continuous (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] :
    (indEtaleBaseChangeFunctor R S).op.IsContinuous
      (indEtaleAlgebraTopology R) (indEtaleAlgebraTopology S) where
  op_comp_isSheaf_of_types G := by
    let B := (indEtaleBaseChangeFunctor R S).op
    let E := indEtaleAlgebraSheafEquiv S
    let G' := E.functor.obj G
    haveI : (indEtaleAlgebraSpec R).IsContinuous
        (indEtaleAlgebraTopology R) (ProEt.topology (Spec (.of R))) := by
      unfold indEtaleAlgebraTopology
      infer_instance
    haveI := Functor.isContinuous_comp (indEtaleAlgebraSpec R)
      (proetaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R S))))
      (indEtaleAlgebraTopology R) (ProEt.topology (Spec (.of R)))
      (ProEt.topology (Spec (.of S)))
    haveI : (B ⋙ indEtaleAlgebraSpec S).IsContinuous
        (indEtaleAlgebraTopology R) (ProEt.topology (Spec (.of S))) :=
      Functor.isContinuous_of_iso (indEtaleSpecBaseChangeIso R S).symm _ _
    let e : G.obj ≅ (indEtaleAlgebraSpec S).op ⋙ G'.obj :=
      (sheafToPresheaf (indEtaleAlgebraTopology S) (Type (u + 1))).mapIso (E.unitIso.app G)
    apply Presieve.isSheaf_iso _ (Functor.isoWhiskerLeft B.op e).symm
    exact (B ⋙ indEtaleAlgebraSpec S).op_comp_isSheaf_of_types _ _ G'

end Ladic
