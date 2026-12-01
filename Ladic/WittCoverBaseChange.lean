/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ProetaleBaseChange
import Ladic.WittCoefficientDescent
import Suzuki.WittDeckComparison

/-! The AS-Witt torsor commutes with base change, including its deck action. -/
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct
universe u
set_option backward.isDefEq.respectTransparency false
namespace Ladic
open Suzuki
variable {A B : Type u} [CommRing A] [Nontrivial A] [CharP A 2]
  [CommRing B] [Nontrivial B] [CharP B 2] [Algebra A B]

noncomputable def wittCoverBaseChangeMap (f : W₂ A) :
    wittCover (W₂.map (algebraMap A B) f) ⟶ wittCover f :=
  Spec.map (CommRingCat.ofHom (wittBaseChangeHom (B := B) f).toRingHom)

noncomputable def wittCoverBaseChangeIso (f : W₂ A) :
    wittCover (W₂.map (algebraMap A B) f) ≅
      pullback (wittCoverMap f) (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
  Scheme.Spec.mapIso (wittBaseChangeEquiv (B := B) f).toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso A B (WittAlgebra f)).symm ≪≫ pullbackSymmetry _ _

@[reassoc (attr := simp)]
theorem wittCoverBaseChangeIso_fst (f : W₂ A) :
    (wittCoverBaseChangeIso (B := B) f).hom ≫ pullback.fst _ _ =
      wittCoverBaseChangeMap (B := B) f := by
  dsimp only [wittCoverMap]
  change (Spec.map (CommRingCat.ofHom (wittBaseChangeEquiv (B := B) f).toRingHom) ≫
    (pullbackSpecIso A B (WittAlgebra f)).inv ≫ (pullbackSymmetry _ _).hom) ≫ _ = _
  simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, pullbackSpecIso_inv_snd]
  rw [← Spec.map_comp]
  apply congrArg (fun e : CommRingCat.of (WittAlgebra f) ⟶
      CommRingCat.of (WittAlgebra (W₂.map (algebraMap A B) f)) => Spec.map e)
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (wittTensorForward_includeRight (B := B) f)

@[reassoc (attr := simp)]
theorem wittCoverBaseChangeIso_snd (f : W₂ A) :
    (wittCoverBaseChangeIso (B := B) f).hom ≫ pullback.snd _ _ =
      wittCoverMap (W₂.map (algebraMap A B) f) := by
  dsimp only [wittCoverMap]
  change (Spec.map (CommRingCat.ofHom (wittBaseChangeEquiv (B := B) f).toRingHom) ≫
    (pullbackSpecIso A B (WittAlgebra f)).inv ≫ (pullbackSymmetry _ _).hom) ≫ _ = _
  simp only [Category.assoc, pullbackSymmetry_hom_comp_snd, pullbackSpecIso_inv_fst]
  rw [← Spec.map_comp]
  apply congrArg (fun e : CommRingCat.of B ⟶
      CommRingCat.of (WittAlgebra (W₂.map (algebraMap A B) f)) => Spec.map e)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (wittBaseChangeEquiv (B := B) f).commutes x

theorem wittCoverBaseChangeMap_deck (f : W₂ A) (d : Multiplicative (ZMod 4)) :
    wittCoverTranslation (W₂.map (algebraMap A B) f) d ≫ wittCoverBaseChangeMap (B := B) f =
      wittCoverBaseChangeMap (B := B) f ≫ wittCoverTranslation f d := by
  change Spec.map (CommRingCat.ofHom (wittCyclicAction (W₂.map (algebraMap A B) f) d).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (wittBaseChangeHom (B := B) f).toRingHom) =
    Spec.map (CommRingCat.ofHom (wittBaseChangeHom (B := B) f).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (wittCyclicAction f d).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun e : CommRingCat.of (WittAlgebra f) ⟶
      CommRingCat.of (WittAlgebra (W₂.map (algebraMap A B) f)) => Spec.map e)
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom
    (wittBaseChangeHom_deck (B := B) f (wittCyclicGroupEquiv d).toAdd).symm

noncomputable def wittProetaleBaseChangeIso (f : W₂ A) :
    wittProetaleObject (W₂.map (algebraMap A B) f) ≅
      (proetaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
        (wittProetaleObject f) :=
  MorphismProperty.Over.isoMk (wittCoverBaseChangeIso f) (wittCoverBaseChangeIso_snd f)

theorem wittProetaleBaseChangeIso_deck (f : W₂ A) (d : Multiplicative (ZMod 4)) :
    (wittProetaleAction (W₂.map (algebraMap A B) f) d).inv ≫
        (wittProetaleBaseChangeIso (B := B) f).hom =
      (wittProetaleBaseChangeIso (B := B) f).hom ≫
        (proetaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
          (wittProetaleAction f d).inv := by
  apply MorphismProperty.Over.Hom.ext
  change wittCoverTranslation (W₂.map (algebraMap A B) f) d ≫
      (wittCoverBaseChangeIso (B := B) f).hom =
    (wittCoverBaseChangeIso (B := B) f).hom ≫
      pullback.lift (pullback.fst _ _ ≫ wittCoverTranslation f d) (pullback.snd _ _) _
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, wittCoverBaseChangeIso_fst,
      wittCoverBaseChangeIso_fst_assoc]
    exact wittCoverBaseChangeMap_deck f d
  · simp only [Category.assoc, pullback.lift_snd, wittCoverBaseChangeIso_snd]
    exact wittCoverTranslation_over _ d
end Ladic
