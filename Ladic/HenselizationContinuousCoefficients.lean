/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.JacobsonContinuousCoefficients
public import Ladic.HenselianSplitCover
public import Ladic.SplitCoverStability
public import Ladic.HenselianNeighborhoodPair

@[expose] public section
open TopologicalSpace
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Transport of continuous coefficient rings along a homeomorphism. -/
def continuousCoefficientsHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (K : Type v) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K] : C(Y, K) ≃+* C(X, K) where
  toFun f := f.comp ⟨e, e.continuous_toFun⟩
  invFun f := f.comp ⟨e.symm, e.symm.continuous_toFun⟩
  left_inv f := by ext x; exact congrArg f (e.apply_symm_apply x)
  right_inv f := by ext x; exact congrArg f (e.symm_apply_apply x)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- The coefficient restriction theorem for a specified surjection, with
the forward map retaining the given ring homomorphism. -/
theorem jacobsonSurjectiveContinuousCoefficients_bijective
    {R S : Type u} [CommRing R] [CommRing S]
    (hR : HasSplitOpenCovers (PrimeSpectrum R)) (φ : R →+* S)
    (hφ : Function.Surjective φ) (hker : RingHom.ker φ ≤ Ideal.jacobson ⊥)
    (K : Type v) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] :
    Function.Bijective (fun f : C(PrimeSpectrum R, K) =>
      f.comp ⟨PrimeSpectrum.comap φ, PrimeSpectrum.continuous_comap φ⟩) := by
  let e := φ.quotientKerEquivOfSurjective hφ
  let a := jacobsonContinuousCoefficientsEquiv R hR (RingHom.ker φ) hker K
  let b := continuousCoefficientsHomeomorph (PrimeSpectrum.homeomorphOfRingEquiv e).symm K
  have he : e.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker φ)) = φ := by
    ext r
    exact RingHom.quotientKerEquivOfSurjective_apply_mk hφ r
  have hcomp : (fun f : C(PrimeSpectrum R, K) =>
      f.comp ⟨PrimeSpectrum.comap φ, PrimeSpectrum.continuous_comap φ⟩) =
      fun f => b (a f) := by
    funext f
    ext p
    change f (PrimeSpectrum.comap φ p) =
      f (PrimeSpectrum.comap (Ideal.Quotient.mk (RingHom.ker φ))
        (PrimeSpectrum.comap e.toRingHom p))
    rw [← PrimeSpectrum.comap_comp_apply, he]
  rw [hcomp]
  exact b.bijective.comp a.bijective

noncomputable def jacobsonSurjectiveContinuousCoefficientsEquiv
    {R S : Type u} [CommRing R] [CommRing S]
    (hR : HasSplitOpenCovers (PrimeSpectrum R)) (φ : R →+* S)
    (hφ : Function.Surjective φ) (hker : RingHom.ker φ ≤ Ideal.jacobson ⊥)
    (K : Type v) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] :
    C(PrimeSpectrum R, K) ≃+* C(PrimeSpectrum S, K) :=
  RingEquiv.ofBijective
    ({
      toFun := fun f => f.comp ⟨PrimeSpectrum.comap φ, PrimeSpectrum.continuous_comap φ⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl } : C(PrimeSpectrum R, K) →+* C(PrimeSpectrum S, K))
    (jacobsonSurjectiveContinuousCoefficients_bijective hR φ hφ hker K)

/-- On every split affine object of the closed site, evaluation from its
constructed henselization identifies continuous coefficient rings. The
forward map is pullback along the canonical evaluation map, not an
arbitrarily chosen ring isomorphism. -/
noncomputable def henselizationContinuousCoefficientsEquiv
    (R : Type u) [CommRing R] (I : Ideal R) (B : Type u) [CommRing B]
    [Algebra R B] [Algebra (R ⧸ I) B] [IsScalarTower R (R ⧸ I) B]
    (hiB : IsIndEtale (R ⧸ I) B) (hB : HasSplitWeaklyEtaleCovers B)
    (K : Type v) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] :
    C(PrimeSpectrum (etaleNeighborhoodColimit R B), K) ≃+* C(PrimeSpectrum B, K) :=
  jacobsonSurjectiveContinuousCoefficientsEquiv
    (splitCovers_wStrictLocal (etaleNeighborhoodColimit R B)
      (etaleNeighborhoodColimit_splitCovers R B hB)).1.2
    (etaleNeighborhoodEvaluation R B).hom.toRingHom
    (etaleNeighborhoodEvaluation_surjective R (R ⧸ I) B Ideal.Quotient.mk_surjective hiB)
    (etaleNeighborhoodEvaluation_kernel_le_jacobson R B) K

theorem henselizationContinuousCoefficientsEquiv_apply
    (R : Type u) [CommRing R] (I : Ideal R) (B : Type u) [CommRing B]
    [Algebra R B] [Algebra (R ⧸ I) B] [IsScalarTower R (R ⧸ I) B]
    (hiB : IsIndEtale (R ⧸ I) B) (hB : HasSplitWeaklyEtaleCovers B)
    (K : Type v) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (f : C(PrimeSpectrum (etaleNeighborhoodColimit R B), K)) (p : PrimeSpectrum B) :
    henselizationContinuousCoefficientsEquiv R I B hiB hB K f p =
      f (PrimeSpectrum.comap (etaleNeighborhoodEvaluation R B).hom.toRingHom p) := rfl

end Ladic
