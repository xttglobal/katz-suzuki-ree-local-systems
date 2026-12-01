/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleNeighborhoodUniversal

@[expose] public section
open CategoryTheory
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The neighborhood universal property in the algebra-map interface. -/
theorem etaleNeighborhoodEvaluation_algHom_bijective (R S A : Type u)
    [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
    [Algebra.Etale R A] : Function.Bijective
      (fun f : A →ₐ[R] etaleNeighborhoodColimit R S =>
        (etaleNeighborhoodEvaluation R S).hom.comp f) := by
  constructor
  · intro f g hfg
    have h : (ConcreteCategory.ofHom (C := CommAlgCat R) f :
        CommAlgCat.of R A ⟶ etaleNeighborhoodColimit R S) =
        ConcreteCategory.ofHom (C := CommAlgCat R) g :=
      (etaleNeighborhoodEvaluation_bijective R S (CommAlgCat.of R A)).injective
        (CommAlgCat.hom_ext hfg)
    exact congrArg CommAlgCat.Hom.hom h
  · intro f
    obtain ⟨g, hg⟩ := (etaleNeighborhoodEvaluation_bijective R S
      (CommAlgCat.of R A)).surjective (CommAlgCat.ofHom f)
    exact ⟨g.hom, congrArg CommAlgCat.Hom.hom hg⟩

end Ladic
