/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NeighborhoodRestrictedUniversal

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A map between ind-étale R-algebras is ind-étale. This is the
ind-étale cancellation statement of BS Proposition 2.3.3(4), used for
maps of pro-étale affines in Lemma 4.2.2. -/
theorem indEtale_of_restrictScalars (R A B : Type u)
    [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (hA : IsIndEtale R A) (hB : IsIndEtale R B) : IsIndEtale A B := by
  let H := etaleNeighborhoodColimit A B
  letI : Algebra R H := Algebra.compHom H (algebraMap R A)
  haveI : IsScalarTower R A H := .of_algebraMap_eq (fun _ => rfl)
  let evA := (etaleNeighborhoodEvaluation A B).hom
  let ev := evA.restrictScalars R
  obtain ⟨g, hg⟩ := (etaleNeighborhoodEvaluation_restrictScalars_bijective R A B B hB).surjective
    (AlgHom.id R B)
  change ev.comp g = AlgHom.id R B at hg
  have hlinear : g.comp (IsScalarTower.toAlgHom R A B) =
      IsScalarTower.toAlgHom R A H := by
    apply (etaleNeighborhoodEvaluation_restrictScalars_bijective R A B A hA).injective
    apply AlgHom.ext
    intro a
    change evA (g (algebraMap A B a)) = evA (algebraMap A H a)
    exact (DFunLike.congr_fun hg (algebraMap A B a)).trans (evA.commutes a).symm
  let gA : B →ₐ[A] H :=
    { g.toRingHom with commutes' := fun a => DFunLike.congr_fun hlinear a }
  apply indEtale_of_evaluation_section A B gA
  apply AlgHom.ext
  intro b
  exact DFunLike.congr_fun hg b

end Ladic
