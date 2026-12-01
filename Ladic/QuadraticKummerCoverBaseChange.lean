/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleBaseChange
public import Ladic.QuadraticKummerDescent
public import Ladic.QuadraticKummerDeckBaseChange

@[expose] public section

/-! The quadratic Kummer torsor commutes with base change, including its deck action. -/
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct
universe u
set_option backward.isDefEq.respectTransparency false
namespace Ladic
variable {A B : Type u} [CommRing A] [Nontrivial A] [CharP A 3]
  [CommRing B] [Nontrivial B] [CharP B 3] [Algebra A B]

noncomputable def quadraticKummerCoverBaseChangeMap (f : Aˣ) :
    quadraticKummerCover (Units.map (algebraMap A B).toMonoidHom f) ⟶ quadraticKummerCover f :=
  Spec.map (CommRingCat.ofHom (quadraticKummerBaseChangeHom (B := B) (f : A)).toRingHom)

noncomputable def quadraticKummerCoverBaseChangeIso (f : Aˣ) :
    quadraticKummerCover (Units.map (algebraMap A B).toMonoidHom f) ≅
      pullback (quadraticKummerCoverMap f) (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
  Scheme.Spec.mapIso (quadraticKummerBaseChangeEquiv (B := B) (f : A)).toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso A B (QuadraticKummerAlgebra (f : A))).symm ≪≫ pullbackSymmetry _ _

omit [Nontrivial A] [CharP A 3] [Nontrivial B] [CharP B 3] in
@[reassoc (attr := simp)]
theorem quadraticKummerCoverBaseChangeIso_fst (f : Aˣ) :
    (quadraticKummerCoverBaseChangeIso (B := B) f).hom ≫ pullback.fst _ _ =
      quadraticKummerCoverBaseChangeMap (B := B) f := by
  dsimp only [quadraticKummerCoverMap]
  change (Spec.map (CommRingCat.ofHom (quadraticKummerBaseChangeEquiv (B := B) (f : A)).toRingHom) ≫
    (pullbackSpecIso A B (QuadraticKummerAlgebra (f : A))).inv ≫ (pullbackSymmetry _ _).hom) ≫ _ = _
  simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, pullbackSpecIso_inv_snd]
  rw [← Spec.map_comp]
  apply congrArg (fun e : CommRingCat.of (QuadraticKummerAlgebra (f : A)) ⟶
      CommRingCat.of (QuadraticKummerAlgebra (algebraMap A B (f : A))) => Spec.map e)
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (quadraticKummerTensorForward_includeRight (B := B) (f : A))

omit [Nontrivial A] [CharP A 3] [Nontrivial B] [CharP B 3] in
@[reassoc (attr := simp)]
theorem quadraticKummerCoverBaseChangeIso_snd (f : Aˣ) :
    (quadraticKummerCoverBaseChangeIso (B := B) f).hom ≫ pullback.snd _ _ =
      quadraticKummerCoverMap (Units.map (algebraMap A B).toMonoidHom f) := by
  dsimp only [quadraticKummerCoverMap]
  change (Spec.map (CommRingCat.ofHom (quadraticKummerBaseChangeEquiv (B := B) (f : A)).toRingHom) ≫
    (pullbackSpecIso A B (QuadraticKummerAlgebra (f : A))).inv ≫ (pullbackSymmetry _ _).hom) ≫ _ = _
  simp only [Category.assoc, pullbackSymmetry_hom_comp_snd, pullbackSpecIso_inv_fst]
  rw [← Spec.map_comp]
  apply congrArg (fun e : CommRingCat.of B ⟶
      CommRingCat.of (QuadraticKummerAlgebra (algebraMap A B (f : A))) => Spec.map e)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (quadraticKummerBaseChangeEquiv (B := B) (f : A)).commutes x

omit [Nontrivial A] [CharP A 3] [Nontrivial B] [CharP B 3] in
theorem quadraticKummerCoverBaseChangeMap_deck (f : Aˣ) (d : ℤˣ) :
    quadraticKummerCoverTranslation (Units.map (algebraMap A B).toMonoidHom f) d ≫ quadraticKummerCoverBaseChangeMap (B := B) f =
      quadraticKummerCoverBaseChangeMap (B := B) f ≫ quadraticKummerCoverTranslation f d := by
  change Spec.map (CommRingCat.ofHom (quadraticKummerDeckAction (algebraMap A B (f : A)) d).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (quadraticKummerBaseChangeHom (B := B) (f : A)).toRingHom) =
    Spec.map (CommRingCat.ofHom (quadraticKummerBaseChangeHom (B := B) (f : A)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (quadraticKummerDeckAction (f : A) d).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun e : CommRingCat.of (QuadraticKummerAlgebra (f : A)) ⟶
      CommRingCat.of (QuadraticKummerAlgebra (algebraMap A B (f : A))) => Spec.map e)
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom
    (quadraticKummerBaseChangeHom_deck (B := B) (f : A) d).symm

noncomputable def quadraticKummerProetaleBaseChangeIso (f : Aˣ) :
    quadraticKummerProetaleObject (Units.map (algebraMap A B).toMonoidHom f) ≅
      (proetaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
        (quadraticKummerProetaleObject f) :=
  MorphismProperty.Over.isoMk (quadraticKummerCoverBaseChangeIso f) (quadraticKummerCoverBaseChangeIso_snd f)

omit [Nontrivial A] [Nontrivial B] in
theorem quadraticKummerProetaleBaseChangeIso_deck (f : Aˣ) (d : ℤˣ) :
    (quadraticKummerProetaleAction (Units.map (algebraMap A B).toMonoidHom f) d).inv ≫
        (quadraticKummerProetaleBaseChangeIso (B := B) f).hom =
      (quadraticKummerProetaleBaseChangeIso (B := B) f).hom ≫
        (proetaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
          (quadraticKummerProetaleAction f d).inv := by
  apply MorphismProperty.Over.Hom.ext
  change quadraticKummerCoverTranslation (Units.map (algebraMap A B).toMonoidHom f) d ≫
      (quadraticKummerCoverBaseChangeIso (B := B) f).hom =
    (quadraticKummerCoverBaseChangeIso (B := B) f).hom ≫
      pullback.lift (pullback.fst _ _ ≫ quadraticKummerCoverTranslation f d) (pullback.snd _ _) _
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, quadraticKummerCoverBaseChangeIso_fst,
      quadraticKummerCoverBaseChangeIso_fst_assoc]
    exact quadraticKummerCoverBaseChangeMap_deck f d
  · simp only [Category.assoc, pullback.lift_snd, quadraticKummerCoverBaseChangeIso_snd]
    exact quadraticKummerCoverTranslation_over _ d
end Ladic
