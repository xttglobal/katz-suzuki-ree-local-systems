/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IdempotentFactorMaps
public import Ladic.NeighborhoodAbsoluteTarget
public import Ladic.EtaleClosedPointCover
public import Ladic.HenselianLocalQuotient

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Evaluation is injective on idempotents. This is uniqueness for points
of the standard étale algebra representing an idempotent. -/
theorem etaleNeighborhoodEvaluation_idempotents_injective (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S]
    (d d' : etaleNeighborhoodColimit R S)
    (hd : IsIdempotentElem d) (hd' : IsIdempotentElem d')
    (h : (etaleNeighborhoodEvaluation R S).hom d =
      (etaleNeighborhoodEvaluation R S).hom d') : d = d' := by
  let P := idempotentStandardEtalePair R
  let g := P.lift d (idempotentStandardEtalePair_hasMap R _ d hd)
  let g' := P.lift d' (idempotentStandardEtalePair_hasMap R _ d' hd')
  have he : (etaleNeighborhoodEvaluation R S).hom.comp g =
      (etaleNeighborhoodEvaluation R S).hom.comp g' := by
    apply P.hom_ext
    simpa only [AlgHom.comp_apply, g, g', StandardEtalePair.lift_X] using h
  have hh := (etaleNeighborhoodEvaluation_algHom_bijective R S P.Ring).injective he
  simpa only [g, g', StandardEtalePair.lift_X] using DFunLike.congr_fun hh P.X

/-- Étale points on a factor of the target lift to the corresponding
factor of the neighborhood colimit. -/
theorem etaleNeighborhoodEvaluation_factor_points_surjective (R S A : Type u)
    [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
    [Algebra.Etale R A] (d : etaleNeighborhoodColimit R S)
    (hd : IsIdempotentElem d) : Function.Surjective
      (fun g : A →ₐ[R] idempotentFactor (etaleNeighborhoodColimit R S) d =>
        (idempotentFactorMap R _ S (etaleNeighborhoodEvaluation R S).hom d).comp g) := by
  intro f
  let H := etaleNeighborhoodColimit R S
  let ev := (etaleNeighborhoodEvaluation R S).hom
  let e := ev d
  have he : IsIdempotentElem e := hd.map ev
  let E := idempotentFactorProductEquiv R S e he
  let p : (A × R) →ₐ[R] S :=
    E.symm.toAlgHom.comp (f.prodMap (Algebra.ofId R (S ⧸ Ideal.span {e})))
  haveI : Algebra.Etale R (A × R) := etale_prod R A R
  obtain ⟨G, hG⟩ := (etaleNeighborhoodEvaluation_algHom_bijective R S (A × R)).surjective p
  have hp : p (1, 0) = e := by
    apply E.injective
    change E (E.symm (f 1, algebraMap R (S ⧸ Ideal.span {e}) 0)) = E e
    rw [E.apply_symm_apply, map_one, map_zero]
    exact (idempotentFactorProductEquiv_self R S e he).symm
  have hproj : G (1, 0) = d := by
    have hidem : IsIdempotentElem (G (1, 0)) := by
      change G (1, 0) * G (1, 0) = G (1, 0)
      rw [← map_mul]
      congr 1
      ext <;> simp
    exact etaleNeighborhoodEvaluation_idempotents_injective R S _ _ hidem hd
      ((DFunLike.congr_fun hG (1, 0)).trans hp)
  let q := Ideal.Quotient.mkₐ R (Ideal.span {1 - d})
  have hone : (q.comp G) (1, 0) = 1 := by
    change q (G (1, 0)) = 1
    rw [hproj]
    exact idempotentFactor_mk_self H d
  let g := algHom_prod_fst_of_projector R A R (idempotentFactor H d) (q.comp G) hone
  refine ⟨g, ?_⟩
  ext a
  change Ideal.Quotient.mk (Ideal.span {1 - e}) (ev (G (a, 0))) = f a
  rw [show ev (G (a, 0)) = p (a, 0) from DFunLike.congr_fun hG (a, 0)]
  exact congrArg Prod.fst
    (E.apply_symm_apply (f a, algebraMap R (S ⧸ Ideal.span {e}) 0))

/-- The factor comparison has the full étale-point universal property,
including uniqueness. -/
theorem etaleNeighborhoodEvaluation_factor_points_bijective (R S A : Type u)
    [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
    [Algebra.Etale R A] (d : etaleNeighborhoodColimit R S)
    (hd : IsIdempotentElem d) : Function.Bijective
      (fun g : A →ₐ[R] idempotentFactor (etaleNeighborhoodColimit R S) d =>
        (idempotentFactorMap R _ S (etaleNeighborhoodEvaluation R S).hom d).comp g) := by
  refine ⟨?_, etaleNeighborhoodEvaluation_factor_points_surjective R S A d hd⟩
  apply unramified_postcomp_injective_of_jacobson R A _ _
  exact idempotentFactorMap_kernel_le_jacobson R _ S
    (etaleNeighborhoodEvaluation R S).hom
    (etaleNeighborhoodEvaluation_kernel_le_jacobson R S) d hd

end Ladic
