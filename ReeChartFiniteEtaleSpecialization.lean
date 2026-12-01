/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeChartHenselianReduction
import GaussChartFiniteEtaleLift

/-! Canonical specialization of finite étale covers of a Henselian
model. A section of the reduction map gives the inverse to reduction,
naturally on all finite étale algebras and their morphisms. Its generic
fibre is the pullback along the composite of the section and generic
inclusion. Naturality includes every translation of a finite torsor. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Polynomial Ladic Algebra.TensorProduct CategoryTheory
open scoped TensorProduct
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000

def finiteEtaleAlong {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    CommAlgCat.FiniteEtale.{0} R ⥤ CommAlgCat.FiniteEtale.{0} S := by
  letI := f.toAlgebra
  exact CommAlgCat.FiniteEtale.baseChange R S

def finiteEtaleAlongComp {D B T : Type} [CommRing D] [CommRing B] [CommRing T]
    (s : D →+* B) (g : B →+* T) :
    finiteEtaleAlong s ⋙ finiteEtaleAlong g ≅ finiteEtaleAlong (g.comp s) := by
  letI := s.toAlgebra
  letI := g.toAlgebra
  letI := (g.comp s).toAlgebra
  letI : IsScalarTower D B T := IsScalarTower.of_algebraMap_eq' rfl
  refine NatIso.ofComponents (fun C => CommAlgCat.FiniteEtale.isoMk
    (Algebra.TensorProduct.cancelBaseChange D B T T C)) ?_
  intro C E f
  ext x
  change Algebra.TensorProduct.cancelBaseChange D B T T E
      ((Algebra.TensorProduct.map (AlgHom.id T T) (Algebra.TensorProduct.map (AlgHom.id B B) f.hom.hom)) x) =
    Algebra.TensorProduct.map (AlgHom.id T T) f.hom.hom (Algebra.TensorProduct.cancelBaseChange D B T T C x)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb]
  | tmul t y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add _ _ ha hb => simp only [TensorProduct.tmul_add,map_add,ha,hb]
    | tmul b c =>
      rw [Algebra.TensorProduct.cancelBaseChange_tmul D B T T C t b c]
      simp

def splitFiniteEtaleReduction {D B : Type} [CommRing D] [CommRing B]
    (s : D →+* B) (q : B →+* D) (split : q.comp s = RingHom.id D) :
    finiteEtaleAlong s ⋙ finiteEtaleAlong q ≅ 𝟭 (CommAlgCat.FiniteEtale.{0} D) :=
  finiteEtaleAlongComp s q ≪≫ eqToIso (congrArg finiteEtaleAlong split) ≪≫
    CommAlgCat.FiniteEtale.baseChangeSelfIso D

/-- Equivalence of finite étale algebras under Henselian reduction,
Stacks Project, Tag 09ZL. This is the usual affine theorem for every
surjection of rings, with the tensor base-change functor. -/
def HenselianFiniteEtaleEquivalence : Prop :=
  ∀ {B D : Type} [CommRing B] [CommRing D] (q : B →+* D), Function.Surjective q →
    HenselianRing B (RingHom.ker q) → (finiteEtaleAlong q).IsEquivalence

def splitFiniteEtaleLiftIso {D B : Type} [CommRing D] [CommRing B]
    (s : D →+* B) (q : B →+* D) (split : q.comp s = RingHom.id D)
    [(finiteEtaleAlong q).IsEquivalence] :
    finiteEtaleAlong s ≅ (finiteEtaleAlong q).inv :=
  let F := finiteEtaleAlong s
  let E := (finiteEtaleAlong q).asEquivalence
  (Functor.rightUnitor F).symm ≪≫ Functor.isoWhiskerLeft F E.unitIso ≪≫
    (Functor.associator F E.functor E.inverse).symm ≪≫
    Functor.isoWhiskerRight (splitFiniteEtaleReduction s q split) E.inverse ≪≫ Functor.leftUnitor _

def finiteEtaleSpecializationIso {D B T : Type} [CommRing D] [CommRing B] [CommRing T]
    (s : D →+* B) (q : B →+* D) (g : B →+* T) (split : q.comp s = RingHom.id D)
    [(finiteEtaleAlong q).IsEquivalence] :
    (finiteEtaleAlong q).inv ⋙ finiteEtaleAlong g ≅ finiteEtaleAlong (g.comp s) :=
  Functor.isoWhiskerRight (splitFiniteEtaleLiftIso s q split).symm _ ≪≫ finiteEtaleAlongComp s g

end Katz.GaussChartSpecialization
