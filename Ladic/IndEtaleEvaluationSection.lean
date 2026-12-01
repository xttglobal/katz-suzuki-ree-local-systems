/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleNeighborhoodUniversal
public import Ladic.IndEtaleBaseChange

@[expose] public section
open CategoryTheory
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The ind-étale neighborhood universal property for algebra maps. -/
theorem indEtaleNeighborhoodEvaluation_algHom_bijective (R S B : Type u)
    [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra R B]
    (hB : IsIndEtale R B) : Function.Bijective
      (fun g : B →ₐ[R] etaleNeighborhoodColimit R S =>
        (etaleNeighborhoodEvaluation R S).hom.comp g) := by
  constructor
  · intro f g h
    have hh := (indEtaleNeighborhoodEvaluation_bijective R S (CommAlgCat.of R B) hB).injective
      (a₁ := CommAlgCat.ofHom f) (a₂ := CommAlgCat.ofHom g) (CommAlgCat.hom_ext h)
    exact congrArg CommAlgCat.Hom.hom hh
  · intro f
    obtain ⟨g, hg⟩ := (indEtaleNeighborhoodEvaluation_bijective R S
      (CommAlgCat.of R B) hB).surjective (CommAlgCat.ofHom f)
    exact ⟨g.hom, congrArg CommAlgCat.Hom.hom hg⟩

/-- A section of neighborhood evaluation supplies an ind-étale
presentation: the section is automatically the inverse by universality. -/
theorem indEtale_of_evaluation_section (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (g : S →ₐ[R] etaleNeighborhoodColimit R S)
    (hg : (etaleNeighborhoodEvaluation R S).hom.comp g = AlgHom.id R S) :
    IsIndEtale R S := by
  let ev := (etaleNeighborhoodEvaluation R S).hom
  have hi := etaleNeighborhoodColimit_isIndEtale R S
  have he : g.comp ev = AlgHom.id R (etaleNeighborhoodColimit R S) := by
    apply (indEtaleNeighborhoodEvaluation_algHom_bijective R S _ hi).injective
    change ev.comp (g.comp ev) = ev.comp (AlgHom.id R _)
    rw [← AlgHom.comp_assoc, hg, AlgHom.id_comp, AlgHom.comp_id]
  have hinj : Function.Injective ev :=
    (show Function.LeftInverse g ev from fun x => DFunLike.congr_fun he x).injective
  have hsurj : Function.Surjective ev :=
    (show Function.RightInverse g ev from fun x => DFunLike.congr_fun hg x).surjective
  exact indEtale_of_algEquiv R (AlgEquiv.ofBijective ev ⟨hinj, hsurj⟩) hi

end Ladic
