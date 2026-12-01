/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselizationSurjective
public import Mathlib.RingTheory.Unramified.LocalStructure

@[expose] public section
open CategoryTheory CategoryTheory.Limits IsLocalRing
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- Evaluation of the neighborhood colimit reflects units: invert an
element at an étale stage whose image in the target is invertible. -/
instance etaleNeighborhoodEvaluation_isLocalHom :
    IsLocalHom (etaleNeighborhoodEvaluation R S).hom.toRingHom := by
  constructor
  intro x hx
  obtain ⟨A, hA, f, a, ha⟩ := indEtale_element_stage R
    (etaleNeighborhoodColimit R S) (etaleNeighborhoodColimit_isIndEtale R S) x
  haveI := hA
  let p : A →ₐ[R] S := (etaleNeighborhoodEvaluation R S).hom.comp f.hom
  have hu : IsUnit (p a) := by
    change IsUnit ((etaleNeighborhoodEvaluation R S).hom (f.hom a))
    rw [ha]
    exact hx
  haveI : Algebra.Etale R (Localization.Away a) := Algebra.Etale.comp R A _
  let p' : Localization.Away a →ₐ[R] S := IsLocalization.Away.liftAlgHom a hu (f := p)
  obtain ⟨g, hg⟩ := (etaleNeighborhoodEvaluation_bijective R S
    (CommAlgCat.of R (Localization.Away a))).surjective (CommAlgCat.ofHom p')
  dsimp only at hg
  let i : A ⟶ CommAlgCat.of R (Localization.Away a) :=
    ConcreteCategory.ofHom (C := CommAlgCat R) (IsScalarTower.toAlgHom R A (Localization.Away a))
  have hi : i ≫ g = f := by
    apply (etaleNeighborhoodEvaluation_bijective R S A).injective
    dsimp only
    rw [Category.assoc, hg]
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro b
    exact IsLocalization.Away.lift_eq a hu b
  have hax : g.hom (algebraMap A (Localization.Away a) a) = x :=
    (congrArg (fun t : A ⟶ etaleNeighborhoodColimit R S => t.hom a) hi).trans ha
  rw [← hax]
  exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).map g.hom

/-- The neighborhood colimit of a local target is a local ring. -/
instance etaleNeighborhoodColimit_isLocalRing [IsLocalRing S] :
    IsLocalRing (etaleNeighborhoodColimit R S) :=
  RingHom.domain_isLocalRing (etaleNeighborhoodEvaluation R S).hom.toRingHom

end Ladic
