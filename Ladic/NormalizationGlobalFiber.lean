/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NormalizationChartCover
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! Prime fibers in an open normalization chart are the entire fibers of
the original scheme morphism. A closed image also supplies maximality of
the base prime. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u

 theorem spec_fieldPoint_eq_ker {B K : Type u} [CommRing B] [Field K] (φ : B →+* K) :
    (Spec.map (CommRingCat.ofHom φ)) (IsLocalRing.closedPoint K) =
      (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum B) := by
  apply PrimeSpectrum.ext
  change Ideal.comap φ (IsLocalRing.maximalIdeal K) = RingHom.ker φ
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

 theorem chart_point_maximal {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j] (p : PrimeSpectrum A)
    (hc : IsClosed ({j p} : Set Y)) : p.asIdeal.IsMaximal := by
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp
  have he : j ⁻¹' ({j p} : Set Y) = {p} := by
    ext z
    exact j.isOpenEmbedding.injective.eq_iff
  change IsClosed ({p} : Set (Spec (.of A)))
  rw [← he]
  exact hc.preimage j.continuous

 theorem chart_fieldPoint_base_eq {A B K : Type u}
    [CommRing A] [CommRing B] [Field K] [Algebra A B]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (j : Spec (.of A) ⟶ Y)
    (k : Spec (.of B) ⟶ X)
    (hs : k ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
    (φ : B →+* K) (a : Spec (.of K) ⟶ X)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ k = a) :
    j (PrimeSpectrum.comap (algebraMap A B) ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩) =
      f (a (IsLocalRing.closedPoint K)) := by
  let P : PrimeSpectrum B := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  have hk : k P = a (IsLocalRing.closedPoint K) := by
    have h := congrArg (fun t : Spec (.of K) ⟶ X => t (IsLocalRing.closedPoint K)) ha
    change k ((Spec.map (CommRingCat.ofHom φ)) (IsLocalRing.closedPoint K)) = _ at h
    rw [spec_fieldPoint_eq_ker] at h
    exact h
  exact (congrArg (fun t : Spec (.of B) ⟶ Y => t P) hs).symm.trans (congrArg f hk)

 theorem chart_fieldPoint_base_maximal {A B K : Type u}
    [CommRing A] [CommRing B] [Field K] [Algebra A B]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j]
    (k : Spec (.of B) ⟶ X)
    (hs : k ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
    (φ : B →+* K) (a : Spec (.of K) ⟶ X)
    (ha : Spec.map (CommRingCat.ofHom φ) ≫ k = a)
    (hc : IsClosed ({f (a (IsLocalRing.closedPoint K))} : Set Y)) :
    ((RingHom.ker φ).under A).IsMaximal := by
  letI := RingHom.ker_isPrime φ
  let P : PrimeSpectrum B := ⟨RingHom.ker φ, inferInstance⟩
  let p : PrimeSpectrum A := PrimeSpectrum.comap (algebraMap A B) P
  have hk : k P = a (IsLocalRing.closedPoint K) := by
    have h := congrArg (fun t : Spec (.of K) ⟶ X => t (IsLocalRing.closedPoint K)) ha
    change k ((Spec.map (CommRingCat.ofHom φ)) (IsLocalRing.closedPoint K)) = _ at h
    rw [spec_fieldPoint_eq_ker] at h
    exact h
  have hj : j p = f (k P) :=
    (congrArg (fun t : Spec (.of B) ⟶ Y => t P) hs).symm
  have hcp : IsClosed ({j p} : Set Y) := by
    rw [hj, hk]
    exact hc
  exact chart_point_maximal j p hcp

 def normalizationFiberPoint {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (j : Spec (.of A) ⟶ Y) (k : Spec (.of B) ⟶ X)
    (hs : k ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
    (p : PrimeSpectrum A) (Q : p.asIdeal.primesOver B) : {x : X // f x = j p} := by
  let q : PrimeSpectrum B := ⟨Q.1, Q.property.1⟩
  have hp : PrimeSpectrum.comap (algebraMap A B) q = p := by
    apply PrimeSpectrum.ext
    exact Q.property.2.over.symm
  refine ⟨k q, ?_⟩
  exact (congrArg (fun t : Spec (.of B) ⟶ Y => t q) hs).trans (congrArg j hp)

 theorem normalizationFiberPoint_bijective {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j]
    (k : Spec (.of B) ⟶ X) [IsOpenImmersion k]
    (hs : k ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
    (hr : ∀ x : X, (∃ q, k q = x) ↔ ∃ v, j v = f x)
    (p : PrimeSpectrum A) : Function.Bijective (normalizationFiberPoint f j k hs p) := by
  constructor
  · intro Q R he
    have hq := k.isOpenEmbedding.injective (congrArg Subtype.val he)
    exact Subtype.ext (congrArg PrimeSpectrum.asIdeal hq)
  · intro x
    obtain ⟨q, hq⟩ := (hr x.val).mpr ⟨p, x.property.symm⟩
    have hp : PrimeSpectrum.comap (algebraMap A B) q = p := by
      apply j.isOpenEmbedding.injective
      exact (congrArg (fun t : Spec (.of B) ⟶ Y => t q) hs).symm.trans
        ((congrArg f hq).trans x.property)
    have hl : q.asIdeal.LiesOver p.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal hp).symm⟩
    exact ⟨⟨q.asIdeal, q.isPrime, hl⟩, Subtype.ext hq⟩

 def normalizationFiberEquiv {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j]
    (k : Spec (.of B) ⟶ X) [IsOpenImmersion k]
    (hs : k ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
    (hr : ∀ x : X, (∃ q, k q = x) ↔ ∃ v, j v = f x)
    (p : PrimeSpectrum A) : p.asIdeal.primesOver B ≃ {x : X // f x = j p} :=
  Equiv.ofBijective _ (normalizationFiberPoint_bijective f j k hs hr p)

 theorem normalizationFiberEquiv_apply {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j]
    (k : Spec (.of B) ⟶ X) [IsOpenImmersion k]
    (hs : k ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
    (hr : ∀ x : X, (∃ q, k q = x) ↔ ∃ v, j v = f x)
    (p : PrimeSpectrum A) (Q : p.asIdeal.primesOver B) :
    (normalizationFiberEquiv f j k hs hr p Q).val = k ⟨Q.1, Q.property.1⟩ := rfl

end Ladic
