/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NeighborhoodPartitions
public import Ladic.NeighborhoodFactorLinearLift
public import Ladic.IndEtaleStandardExtension
public import Mathlib.RingTheory.Unramified.LocalStructure

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Étale points in a target with split open covers give retractions
over its neighborhood ring. Standard charts are lifted on a finite
orthogonal partition and then glued by the product decomposition. -/
theorem etaleNeighborhood_etale_retraction_of_point (R S A : Type u)
    [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
    [Algebra (etaleNeighborhoodColimit R S) A]
    [IsScalarTower R (etaleNeighborhoodColimit R S) A]
    [Algebra.Etale (etaleNeighborhoodColimit R S) A]
    (hS : HasSplitOpenCovers (PrimeSpectrum S)) (f : A →ₐ[R] S)
    (hf : f.comp (IsScalarTower.toAlgHom R (etaleNeighborhoodColimit R S) A) =
      (etaleNeighborhoodEvaluation R S).hom) :
    Nonempty (A →ₐ[etaleNeighborhoodColimit R S] etaleNeighborhoodColimit R S) := by
  classical
  let H := etaleNeighborhoodColimit R S
  let ev := (etaleNeighborhoodEvaluation R S).hom
  let ι := {s : A // Algebra.IsStandardEtale H (Localization.Away s)}
  let U (s : ι) : Set (PrimeSpectrum S) := PrimeSpectrum.basicOpen (f s.1)
  have hc (x : PrimeSpectrum S) : ∃ s, x ∈ U s := by
    let P := x.asIdeal.comap f.toRingHom
    haveI : P.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨s, hs, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := H) P
    exact ⟨⟨s, hstd⟩, hs⟩
  obtain ⟨t, d, hd, hs⟩ := etaleNeighborhoodEvaluation_cover_partition R S hS U
    (fun s => (PrimeSpectrum.basicOpen (f s.1)).isOpen) hc
  let D (i : t) := idempotentFactor H (d i)
  let T (i : t) := idempotentFactor S (ev (d i))
  let q (i : t) : S →ₐ[R] T i := Ideal.Quotient.mkₐ R (Ideal.span {1 - ev (d i)})
  have hlocal (i : t) : Nonempty (A →ₐ[H] D i) := by
    haveI : Algebra.IsStandardEtale H (Localization.Away i.1.1) := i.1.2
    have hu : IsUnit (q i (f i.1.1)) :=
      isUnit_quotient_one_sub_of_basicOpen_le S (ev (d i)) (f i.1.1) (hs i)
    let F : Localization.Away i.1.1 →ₐ[R] T i :=
      IsLocalization.Away.liftAlgHom i.1.1 hu (f := (q i).comp f)
    have hFA (a : A) : F (algebraMap A (Localization.Away i.1.1) a) = q i (f a) :=
      IsLocalization.Away.lift_eq i.1.1 hu a
    have hF : F.comp (IsScalarTower.toAlgHom R H (Localization.Away i.1.1)) =
        (idempotentFactorMap R H S ev (d i)).comp
          (Ideal.Quotient.mkₐ R (Ideal.span {1 - d i})) := by
      ext x
      change F (algebraMap H (Localization.Away i.1.1) x) = q i (ev x)
      rw [IsScalarTower.algebraMap_apply H A (Localization.Away i.1.1), hFA]
      exact congrArg (q i) (DFunLike.congr_fun hf x)
    have hi : IsIndEtale R (Localization.Away i.1.1) :=
      indEtale_isStandardEtale R H (Localization.Away i.1.1)
        (etaleNeighborhoodColimit_isIndEtale R S)
    obtain ⟨g, _⟩ := etaleNeighborhoodEvaluation_factor_linear_lift R S
      (Localization.Away i.1.1) hi (d i) (hd.idem i) F hF
    exact ⟨g.comp (IsScalarTower.toAlgHom H A (Localization.Away i.1.1))⟩
  let g (i : t) : A →ₐ[H] D i := Classical.choice (hlocal i)
  let E := completeOrthogonal_factorAlgEquiv H d hd
  exact ⟨E.symm.toAlgHom.comp (AlgHom.pi g)⟩

end Ladic
