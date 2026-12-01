/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleBaseChange
public import Ladic.PrimeASCoefficientDescent
public import Ladic.PrimeASDeckBaseChange

@[expose] public section

/-! The Artin–Schreier torsor commutes with base change, including its deck action. -/
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct
universe u
set_option backward.isDefEq.respectTransparency false
namespace Ladic
variable (p : ℕ) [Fact p.Prime] {A B : Type u} [CommRing A] [Nontrivial A] [CharP A p]
  [CommRing B] [Nontrivial B] [CharP B p] [Algebra A B]

noncomputable def primeASCoverBaseChangeMap (f : A) :
    primeASCover p (algebraMap A B f) ⟶ primeASCover p f :=
  Spec.map (CommRingCat.ofHom (primeASBaseChangeHom p (B := B) f).toRingHom)

noncomputable def primeASCoverBaseChangeIso (f : A) :
    primeASCover p (algebraMap A B f) ≅
      pullback (primeASCoverMap p f) (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
  Scheme.Spec.mapIso (primeASBaseChangeEquiv p (B := B) f).toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso A B (PrimeASAlgebra p f)).symm ≪≫ pullbackSymmetry _ _

omit [Fact p.Prime] [Nontrivial A] [CharP A p] [Nontrivial B] [CharP B p] in
@[reassoc (attr := simp)]
theorem primeASCoverBaseChangeIso_fst (f : A) :
    (primeASCoverBaseChangeIso p (B := B) f).hom ≫ pullback.fst _ _ =
      primeASCoverBaseChangeMap p (B := B) f := by
  dsimp only [primeASCoverMap]
  change (Spec.map (CommRingCat.ofHom (primeASBaseChangeEquiv p (B := B) f).toRingHom) ≫
    (pullbackSpecIso A B (PrimeASAlgebra p f)).inv ≫ (pullbackSymmetry _ _).hom) ≫ _ = _
  simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, pullbackSpecIso_inv_snd]
  rw [← Spec.map_comp]
  apply congrArg (fun e : CommRingCat.of (PrimeASAlgebra p f) ⟶
      CommRingCat.of (PrimeASAlgebra p (algebraMap A B f)) => Spec.map e)
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (primeASTensorForward_includeRight p (B := B) f)

omit [Fact p.Prime] [Nontrivial A] [CharP A p] [Nontrivial B] [CharP B p] in
@[reassoc (attr := simp)]
theorem primeASCoverBaseChangeIso_snd (f : A) :
    (primeASCoverBaseChangeIso p (B := B) f).hom ≫ pullback.snd _ _ =
      primeASCoverMap p (algebraMap A B f) := by
  dsimp only [primeASCoverMap]
  change (Spec.map (CommRingCat.ofHom (primeASBaseChangeEquiv p (B := B) f).toRingHom) ≫
    (pullbackSpecIso A B (PrimeASAlgebra p f)).inv ≫ (pullbackSymmetry _ _).hom) ≫ _ = _
  simp only [Category.assoc, pullbackSymmetry_hom_comp_snd, pullbackSpecIso_inv_fst]
  rw [← Spec.map_comp]
  apply congrArg (fun e : CommRingCat.of B ⟶
      CommRingCat.of (PrimeASAlgebra p (algebraMap A B f)) => Spec.map e)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (primeASBaseChangeEquiv p (B := B) f).commutes x

theorem primeASCoverBaseChangeMap_deck (f : A) (d : Multiplicative (ZMod p)) :
    primeASCoverTranslation p (algebraMap A B f) d ≫ primeASCoverBaseChangeMap p (B := B) f =
      primeASCoverBaseChangeMap p (B := B) f ≫ primeASCoverTranslation p f d := by
  change Spec.map (CommRingCat.ofHom (primeASDeckAction p (algebraMap A B f) d).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (primeASBaseChangeHom p (B := B) f).toRingHom) =
    Spec.map (CommRingCat.ofHom (primeASBaseChangeHom p (B := B) f).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (primeASDeckAction p f d).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun e : CommRingCat.of (PrimeASAlgebra p f) ⟶
      CommRingCat.of (PrimeASAlgebra p (algebraMap A B f)) => Spec.map e)
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom
    (primeASBaseChangeHom_deck p (B := B) f d.toAdd).symm

noncomputable def primeASProetaleBaseChangeIso (f : A) :
    primeASProetaleObject p (algebraMap A B f) ≅
      (proetaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
        (primeASProetaleObject p f) :=
  MorphismProperty.Over.isoMk (primeASCoverBaseChangeIso p f) (primeASCoverBaseChangeIso_snd p f)

theorem primeASProetaleBaseChangeIso_deck (f : A) (d : Multiplicative (ZMod p)) :
    (primeASProetaleAction p (algebraMap A B f) d).inv ≫
        (primeASProetaleBaseChangeIso p (B := B) f).hom =
      (primeASProetaleBaseChangeIso p (B := B) f).hom ≫
        (proetaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
          (primeASProetaleAction p f d).inv := by
  apply MorphismProperty.Over.Hom.ext
  change primeASCoverTranslation p (algebraMap A B f) d ≫
      (primeASCoverBaseChangeIso p (B := B) f).hom =
    (primeASCoverBaseChangeIso p (B := B) f).hom ≫
      pullback.lift (pullback.fst _ _ ≫ primeASCoverTranslation p f d) (pullback.snd _ _) _
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, primeASCoverBaseChangeIso_fst,
      primeASCoverBaseChangeIso_fst_assoc]
    exact primeASCoverBaseChangeMap_deck p f d
  · simp only [Category.assoc, pullback.lift_snd, primeASCoverBaseChangeIso_snd]
    exact primeASCoverTranslation_over p _ d
end Ladic
