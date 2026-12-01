/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticCurveGluing
import Suzuki.OpenPushoutPoints

/-! The glued curve adds exactly one point to its affine chart. The new
point is the origin of the infinity chart, whose local ring was computed
as a discrete valuation ring.
-/

namespace Suzuki

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {K : Type u} [Field K]

noncomputable def quadraticInfinityOriginPoint (n : ℕ) : quadraticInfinityCurve (K := K) n :=
  ⟨quadraticInfinityIdeal (K := K) n, (quadraticInfinityIdeal_isMaximal (K := K) n).isPrime⟩

theorem quadraticCurveOverlapToInfinity_mem_range (n : ℕ) (y : quadraticInfinityCurve (K := K) n) :
    y ∈ Set.range (quadraticCurveOverlapToInfinity (K := K) n) ↔ quadraticInfinityZ (K := K) n ∉ y.asIdeal := by
  have hh : Set.range (quadraticCurveOverlapToInfinity (K := K) n) =
      Set.range (Spec.map (CommRingCat.ofHom
        (algebraMap (QuadraticInfinityAlgebra K n) (QuadraticInfinityOverlap K n)))) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(affineAlgebraIso (quadraticOverlapEquiv (K := K) n)).hom x, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨x, hx⟩ := (affineAlgebraIso (quadraticOverlapEquiv (K := K) n)).hom.surjective z
      refine ⟨x, ?_⟩
      change (Spec.map (CommRingCat.ofHom
        (algebraMap (QuadraticInfinityAlgebra K n) (QuadraticInfinityOverlap K n))))
          ((affineAlgebraIso (quadraticOverlapEquiv (K := K) n)).hom x) = _
      rw [hx]
  rw [hh]
  change y ∈ Set.range (PrimeSpectrum.comap (algebraMap (QuadraticInfinityAlgebra K n)
    (QuadraticInfinityOverlap K n))) ↔ _
  rw [PrimeSpectrum.localization_away_comap_range (QuadraticInfinityOverlap K n) (quadraticInfinityZ (K := K) n)]
  rfl

theorem quadraticInfinityOriginPoint_not_mem_overlap (n : ℕ) :
    quadraticInfinityOriginPoint (K := K) n ∉ Set.range (quadraticCurveOverlapToInfinity (K := K) n) := by
  rw [quadraticCurveOverlapToInfinity_mem_range]
  apply not_not_intro
  exact quadraticInfinityOrigin_Z (K := K) n

theorem quadraticInfinityPoint_eq_origin_of_not_overlap (n : ℕ)
    (y : quadraticInfinityCurve (K := K) n) (hy : y ∉ Set.range (quadraticCurveOverlapToInfinity (K := K) n)) :
    y = quadraticInfinityOriginPoint (K := K) n := by
  rw [quadraticCurveOverlapToInfinity_mem_range, not_not] at hy
  apply PrimeSpectrum.ext
  exact quadraticInfinity_prime_above_zero (K := K) n y.asIdeal hy

noncomputable def quadraticGluedInfinityPoint (n : ℕ) : quadraticGluedCurve (K := K) n :=
  quadraticGluedInfinityInclusion (K := K) n (quadraticInfinityOriginPoint (K := K) n)

theorem quadraticGluedCurve_point_cases (n : ℕ) (p : quadraticGluedCurve (K := K) n) :
    (∃ x : quadraticASCurve (K := K) n, quadraticGluedAffineInclusion (K := K) n x = p) ∨
      ∃ y : quadraticInfinityCurve (K := K) n, quadraticGluedInfinityInclusion (K := K) n y = p :=
  openPushout_point_cases _ _ p

theorem quadraticGluedInfinityPoint_not_mem_affine (n : ℕ) :
    quadraticGluedInfinityPoint (K := K) n ∉ Set.range (quadraticGluedAffineInclusion (K := K) n) := by
  change pushout.inr (quadraticCurveOverlapToAffine (K := K) n) (quadraticCurveOverlapToInfinity (K := K) n) (quadraticInfinityOriginPoint (K := K) n) ∉ Set.range (pushout.inl (quadraticCurveOverlapToAffine (K := K) n) (quadraticCurveOverlapToInfinity (K := K) n))
  rw [openPushout_inr_mem_range_inl_iff]
  exact quadraticInfinityOriginPoint_not_mem_overlap (K := K) n

theorem quadraticGluedCurve_eq_infinity_of_not_affine (n : ℕ) (p : quadraticGluedCurve (K := K) n)
    (hp : p ∉ Set.range (quadraticGluedAffineInclusion (K := K) n)) : p = quadraticGluedInfinityPoint (K := K) n := by
  rcases quadraticGluedCurve_point_cases (K := K) n p with ⟨x, hx⟩ | ⟨y, rfl⟩
  · exact (hp ⟨x, hx⟩).elim
  · have hy : y ∉ Set.range (quadraticCurveOverlapToInfinity (K := K) n) := by
      change pushout.inr (quadraticCurveOverlapToAffine (K := K) n) (quadraticCurveOverlapToInfinity (K := K) n) y ∉ Set.range (pushout.inl (quadraticCurveOverlapToAffine (K := K) n) (quadraticCurveOverlapToInfinity (K := K) n)) at hp
      rwa [openPushout_inr_mem_range_inl_iff] at hp
    rw [quadraticInfinityPoint_eq_origin_of_not_overlap (K := K) n y hy]
    rfl

theorem quadraticGluedCurve_affine_complement (n : ℕ) :
    (Set.range (quadraticGluedAffineInclusion (K := K) n))ᶜ = {quadraticGluedInfinityPoint (K := K) n} := by
  ext p
  constructor
  · exact quadraticGluedCurve_eq_infinity_of_not_affine (K := K) n p
  · intro hp
    have hp' : p = quadraticGluedInfinityPoint (K := K) n := hp
    rw [hp']
    exact quadraticGluedInfinityPoint_not_mem_affine (K := K) n

noncomputable def quadraticGluedInfinityStalkIso (n : ℕ) :
    (quadraticGluedCurve (K := K) n).presheaf.stalk (quadraticGluedInfinityPoint (K := K) n) ≅
      CommRingCat.of (QuadraticInfinityLocalRing K n) :=
  (asIso ((quadraticGluedInfinityInclusion (K := K) n).stalkMap (quadraticInfinityOriginPoint (K := K) n))).trans
    (Spec.stalkIso (CommRingCat.of (QuadraticInfinityAlgebra K n)) (quadraticInfinityOriginPoint (K := K) n))

noncomputable def quadraticGluedInfinityStalkEquiv (n : ℕ) :
    (quadraticGluedCurve (K := K) n).presheaf.stalk (quadraticGluedInfinityPoint (K := K) n) ≃+*
      QuadraticInfinityLocalRing K n :=
  (quadraticGluedInfinityStalkIso (K := K) n).commRingCatIsoToRingEquiv

instance quadraticGluedInfinityStalk_isDomain (n : ℕ) :
    IsDomain ((quadraticGluedCurve (K := K) n).presheaf.stalk (quadraticGluedInfinityPoint (K := K) n)) :=
  Function.Injective.isDomain (quadraticGluedInfinityStalkEquiv (K := K) n).toRingHom
    (quadraticGluedInfinityStalkEquiv (K := K) n).injective

instance quadraticGluedInfinityStalk_isDiscreteValuationRing (n : ℕ) :
    IsDiscreteValuationRing
      ((quadraticGluedCurve (K := K) n).presheaf.stalk (quadraticGluedInfinityPoint (K := K) n)) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (quadraticGluedInfinityStalkEquiv (K := K) n).symm

end Suzuki
