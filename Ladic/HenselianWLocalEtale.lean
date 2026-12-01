/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianCoverFactors
public import Ladic.HenselianLocalQuotient
public import Mathlib.RingTheory.Unramified.LocalStructure

@[expose] public section
open TopologicalSpace
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Standard étale points lift into an arbitrary henselian target algebra. -/
theorem henselian_standardEtale_target_lift (R S A : Type u)
    [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
    [Algebra.IsStandardEtale R A] (J : Ideal S) [HenselianRing S J]
    (f : A →ₐ[R] S ⧸ J) :
    ∃ g : A →ₐ[R] S, (Ideal.Quotient.mkₐ R J).comp g = f := by
  let F : S ⊗[R] A →ₐ[S] S ⧸ J :=
    Algebra.TensorProduct.lift (Algebra.ofId S (S ⧸ J)) f (fun _ _ => Commute.all _ _)
  obtain ⟨g, hg⟩ := (henselian_isStandardEtale_comp_bijective S J (S ⊗[R] A)).surjective F
  refine ⟨(g.restrictScalars R).comp Algebra.TensorProduct.includeRight, ?_⟩
  ext a
  simpa [F] using DFunLike.congr_fun hg (1 ⊗ₜ[R] a)

/-- Membership in an ideal can be tested on the factors of a complete orthogonal partition. -/
theorem completeOrthogonal_ideal_mem (R : Type u) [CommRing R]
    {ι : Type u} [Fintype ι] (d : ι → R) (hd : CompleteOrthogonalIdempotents d)
    (I : Ideal R) (a : R)
    (h : ∀ i, Ideal.Quotient.mk (Ideal.span {1 - d i}) a ∈
      I.map (Ideal.Quotient.mk (Ideal.span {1 - d i}))) : a ∈ I := by
  classical
  have hi (i : ι) : d i * a ∈ I := by
    obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (h i)
    have hdiff := Ideal.Quotient.eq.mp hba
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hdiff
    have hz : d i * (b - a) = 0 := by
      rw [hc, ← mul_assoc, mul_sub, mul_one, (hd.idem i).eq, sub_self, zero_mul]
    have heq : d i * b = d i * a := sub_eq_zero.mp (by simpa only [mul_sub] using hz)
    exact heq ▸ I.mul_mem_left (d i) hb
  have hs := I.sum_mem (fun i (_ : i ∈ Finset.univ) => hi i)
  simpa only [← Finset.sum_mul, hd.complete, one_mul] using hs

/-- A denominator subordinate to a basic open becomes a unit under any map sending its support to one. -/
theorem isUnit_map_of_basicOpen_le {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (e s : R) (he : f e = 1)
    (h : PrimeSpectrum.basicOpen e ≤ PrimeSpectrum.basicOpen s) : IsUnit (f s) := by
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp
    ((PrimeSpectrum.basicOpen_le_basicOpen_iff e s).mp h)
  apply isUnit_iff_dvd_one.mpr
  simpa only [map_pow, he, one_pow] using map_dvd f (Ideal.mem_span_singleton.mp hn)

/-- Étale points lift uniquely over any henselian pair whose quotient is w-local. -/
theorem henselianPair_wLocal_etale_comp_bijective (R A : Type u)
    [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A]
    (I : Ideal R) [HenselianRing R I] (h : IsWLocalRing (R ⧸ I)) :
    Function.Bijective (fun g : A →ₐ[R] R => (Ideal.Quotient.mkₐ R I).comp g) := by
  classical
  refine ⟨unramified_comp_quotient_injective R A R I HenselianRing.jac, ?_⟩
  intro f
  let ι := {s : A // Algebra.IsStandardEtale R (Localization.Away s)}
  let U (s : ι) : Set (PrimeSpectrum (R ⧸ I)) := PrimeSpectrum.basicOpen (f s.1)
  have hc (x : PrimeSpectrum (R ⧸ I)) : ∃ s, x ∈ U s := by
    let P := x.asIdeal.comap f.toRingHom
    haveI : P.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨s, hs, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) P
    exact ⟨⟨s, hstd⟩, hs⟩
  obtain ⟨t, d, hd, hsub, hhens⟩ := henselianPair_cover_factors R I h U
    (fun s => (PrimeSpectrum.basicOpen (f s.1)).isOpen) hc
  let S (i : t) := R ⧸ Ideal.span {1 - d i}
  let q (i : t) : R →ₐ[R] S i := Ideal.Quotient.mkₐ R (Ideal.span {1 - d i})
  let J (i : t) := I.map (q i).toRingHom
  let k (i : t) : R ⧸ I →ₐ[R] S i ⧸ J i := Ideal.Quotient.liftₐ I
    ((Ideal.Quotient.mkₐ R (J i)).comp (q i)) (by
      intro a ha
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (q i).toRingHom ha))
  have hk (i : t) (a : R) : k i (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (J i) (q i a) := rfl
  have hde (i : t) : q i (d i) = 1 := by
    have hz : q i (1 - d i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
    exact (sub_eq_zero.mp (by simpa only [map_sub, map_one] using hz)).symm
  have hlocal (i : t) : ∃ g : A →ₐ[R] S i,
      (Ideal.Quotient.mkₐ R (J i)).comp g = (k i).comp f := by
    haveI : HenselianRing (S i) (J i) := hhens i
    haveI : Algebra.IsStandardEtale R (Localization.Away i.1.1) := i.1.2
    have hu : IsUnit (k i (f i.1.1)) := isUnit_map_of_basicOpen_le (k i).toRingHom
      (Ideal.Quotient.mk I (d i)) (f i.1.1) (by
        change k i (Ideal.Quotient.mk I (d i)) = 1
        rw [hk, hde, map_one]) (hsub i)
    let F : Localization.Away i.1.1 →ₐ[R] S i ⧸ J i :=
      IsLocalization.Away.liftAlgHom i.1.1 hu (f := (k i).comp f)
    obtain ⟨g, hg⟩ := henselian_standardEtale_target_lift R (S i)
      (Localization.Away i.1.1) (J i) F
    refine ⟨g.comp (IsScalarTower.toAlgHom R A (Localization.Away i.1.1)), ?_⟩
    ext a
    have heq := DFunLike.congr_fun hg (algebraMap A (Localization.Away i.1.1) a)
    exact heq.trans (IsLocalization.Away.lift_eq i.1.1 hu a)
  choose g hg using hlocal
  let E := completeOrthogonal_factorAlgEquiv R d hd
  let G : A →ₐ[R] R := E.symm.toAlgHom.comp (AlgHom.pi g)
  have hG (i : t) (a : A) : q i (G a) = g i a :=
    congrFun (E.apply_symm_apply (fun j => g j a)) i
  refine ⟨G, ?_⟩
  ext a
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (f a)
  change Ideal.Quotient.mk I (G a) = f a
  rw [← hb]
  apply Ideal.Quotient.eq.mpr
  apply completeOrthogonal_ideal_mem R d hd I (G a - b)
  intro i
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mk (J i) (q i (G a - b)) = 0
  rw [map_sub, hG, map_sub, sub_eq_zero]
  have heq := DFunLike.congr_fun (hg i) a
  change Ideal.Quotient.mk (J i) (g i a) = k i (f a) at heq
  rw [← hb, hk] at heq
  exact heq

end Ladic
