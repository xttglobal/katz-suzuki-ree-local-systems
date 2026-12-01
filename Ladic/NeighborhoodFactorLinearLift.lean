/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NeighborhoodFactorPoints
public import Ladic.IndEtaleTestMaps

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Lifting an ind-étale point into a neighborhood factor preserves the
action of the whole neighborhood ring. Uniqueness on that ring forces
linearity, so no tensor-product replacement of the source is needed. -/
theorem etaleNeighborhoodEvaluation_factor_linear_lift (R S A : Type u)
    [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
    [Algebra (etaleNeighborhoodColimit R S) A]
    [IsScalarTower R (etaleNeighborhoodColimit R S) A]
    (hA : IsIndEtale R A) (d : etaleNeighborhoodColimit R S) (hd : IsIdempotentElem d)
    (f : A →ₐ[R] idempotentFactor S ((etaleNeighborhoodEvaluation R S).hom d))
    (hf : f.comp (IsScalarTower.toAlgHom R (etaleNeighborhoodColimit R S) A) =
      (idempotentFactorMap R _ S (etaleNeighborhoodEvaluation R S).hom d).comp
        (Ideal.Quotient.mkₐ R (Ideal.span {1 - d}))) :
    ∃ g : A →ₐ[etaleNeighborhoodColimit R S]
        idempotentFactor (etaleNeighborhoodColimit R S) d,
      (idempotentFactorMap R _ S (etaleNeighborhoodEvaluation R S).hom d).comp
        (g.restrictScalars R) = f := by
  let H := etaleNeighborhoodColimit R S
  let D := idempotentFactor H d
  let T := idempotentFactor S ((etaleNeighborhoodEvaluation R S).hom d)
  let k : D →ₐ[R] T := idempotentFactorMap R _ S (etaleNeighborhoodEvaluation R S).hom d
  have hk (B : Type u) [CommRing B] [Algebra R B] (hB : IsIndEtale R B) :
      Function.Bijective (fun g : B →ₐ[R] D => k.comp g) := by
    apply indEtale_test_algHom_bijective R D T B k _ hB
    intro C _ _ _
    exact etaleNeighborhoodEvaluation_factor_points_bijective R S C d hd
  obtain ⟨g, hg⟩ := (hk A hA).surjective f
  change k.comp g = f at hg
  have hlin : g.comp (IsScalarTower.toAlgHom R H A) =
      Ideal.Quotient.mkₐ R (Ideal.span {1 - d}) := by
    apply (hk H (etaleNeighborhoodColimit_isIndEtale R S)).injective
    change k.comp (g.comp (IsScalarTower.toAlgHom R H A)) =
      k.comp (Ideal.Quotient.mkₐ R (Ideal.span {1 - d}))
    rw [← AlgHom.comp_assoc, hg]
    exact hf
  let G : A →ₐ[H] D :=
    { g.toRingHom with commutes' := fun x => DFunLike.congr_fun hlin x }
  exact ⟨G, hg⟩

end Ladic
