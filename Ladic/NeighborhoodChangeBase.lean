/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleEvaluationSection
public import Ladic.IndEtaleBaseChange

@[expose] public section
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A map of target algebras over a changed base induces a compatible
map of their neighborhood rings. Only ind-étale base change and the
universal property are used, not general composition. -/
theorem etaleNeighborhood_changeBase_map (R S B T : Type u)
    [CommRing R] [CommRing S] [CommRing B] [CommRing T]
    [Algebra R S] [Algebra R B] [Algebra R T] [Algebra B T] [IsScalarTower R B T]
    (f : S →ₐ[R] T) :
    ∃ g : etaleNeighborhoodColimit R S →+* etaleNeighborhoodColimit B T,
      (etaleNeighborhoodEvaluation B T).hom.toRingHom.comp g =
        f.toRingHom.comp (etaleNeighborhoodEvaluation R S).hom.toRingHom ∧
      g.comp (algebraMap R (etaleNeighborhoodColimit R S)) =
        (algebraMap B (etaleNeighborhoodColimit B T)).comp (algebraMap R B) := by
  let H := etaleNeighborhoodColimit R S
  let H' := etaleNeighborhoodColimit B T
  letI : Algebra R H' := Algebra.compHom H' (algebraMap R B)
  haveI : IsScalarTower R B H' := .of_algebraMap_eq (fun _ => rfl)
  let F : (B ⊗[R] H) →ₐ[B] T :=
    Algebra.TensorProduct.lift (Algebra.ofId B T)
      (f.comp (etaleNeighborhoodEvaluation R S).hom) (fun _ _ => Commute.all _ _)
  have hD : IsIndEtale B (B ⊗[R] H) :=
    indEtale_baseChange R H B (etaleNeighborhoodColimit_isIndEtale R S)
  obtain ⟨p, hp⟩ := (indEtaleNeighborhoodEvaluation_algHom_bijective B T (B ⊗[R] H) hD).surjective F
  let g : H →ₐ[R] H' := (p.restrictScalars R).comp Algebra.TensorProduct.includeRight
  refine ⟨g.toRingHom, ?_, ?_⟩
  · ext x
    change (etaleNeighborhoodEvaluation B T).hom (p (1 ⊗ₜ[R] x)) =
      f ((etaleNeighborhoodEvaluation R S).hom x)
    have hh := DFunLike.congr_fun hp (1 ⊗ₜ[R] x)
    change (etaleNeighborhoodEvaluation B T).hom (p (1 ⊗ₜ[R] x)) =
      F (1 ⊗ₜ[R] x) at hh
    simpa only [F, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
      map_one, one_mul] using hh
  · ext r
    exact g.commutes r

end Ladic
