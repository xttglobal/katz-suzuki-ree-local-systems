/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section
noncomputable section

universe u

namespace Ladic

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- Elements invertible on the closed subscheme defined by `I`. -/
def closedNeighborhoodSubmonoid : Submonoid A :=
  (IsUnit.submonoid (A ⧸ I)).comap (Ideal.Quotient.mk I)

@[simp] theorem mem_closedNeighborhoodSubmonoid (a : A) :
    a ∈ closedNeighborhoodSubmonoid I ↔ IsUnit (Ideal.Quotient.mk I a) := Iff.rfl

/-- The localization whose spectrum consists of the points specializing to `V(I)`. -/
abbrev ClosedNeighborhood := Localization (closedNeighborhoodSubmonoid I)

def closedNeighborhoodProjection : ClosedNeighborhood I →+* A ⧸ I :=
  IsLocalization.lift (fun s : closedNeighborhoodSubmonoid I => s.property)

@[simp] theorem closedNeighborhoodProjection_algebraMap (a : A) :
    closedNeighborhoodProjection I (algebraMap A (ClosedNeighborhood I) a) =
      Ideal.Quotient.mk I a := by
  exact IsLocalization.lift_eq _ a

theorem closedNeighborhoodProjection_surjective :
    Function.Surjective (closedNeighborhoodProjection I) := by
  intro a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨algebraMap A (ClosedNeighborhood I) a,
    closedNeighborhoodProjection_algebraMap I a⟩

theorem closedNeighborhoodProjection_ker :
    RingHom.ker (closedNeighborhoodProjection I) =
      I.map (algebraMap A (ClosedNeighborhood I)) := by
  have hcomap : (RingHom.ker (closedNeighborhoodProjection I)).under A = I := by
    ext a
    change closedNeighborhoodProjection I (algebraMap A (ClosedNeighborhood I) a) = 0 ↔ a ∈ I
    rw [closedNeighborhoodProjection_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
  calc
    _ = ((RingHom.ker (closedNeighborhoodProjection I)).under A).map
        (algebraMap A (ClosedNeighborhood I)) :=
      (IsLocalization.map_under (closedNeighborhoodSubmonoid I) (ClosedNeighborhood I) _).symm
    _ = _ := congrArg (Ideal.map (algebraMap A (ClosedNeighborhood I))) hcomap

theorem closedNeighborhood_map_le_jacobson :
    I.map (algebraMap A (ClosedNeighborhood I)) ≤
      Ideal.jacobson (⊥ : Ideal (ClosedNeighborhood I)) := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  apply Ideal.mem_jacobson_bot.mpr
  intro y
  obtain ⟨⟨b, s⟩, h⟩ := IsLocalization.surj (closedNeighborhoodSubmonoid I) y
  have hab : a * b + (s : A) ∈ closedNeighborhoodSubmonoid I := by
    change IsUnit (Ideal.Quotient.mk I (a * b + (s : A)))
    have hs : IsUnit (Ideal.Quotient.mk I (s : A)) := s.property
    simpa only [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr ha,
      zero_mul, zero_add] using hs
  have hu := IsLocalization.map_units (ClosedNeighborhood I)
    (⟨a * b + (s : A), hab⟩ : closedNeighborhoodSubmonoid I)
  have he : (algebraMap A (ClosedNeighborhood I) a * y + 1) *
      algebraMap A (ClosedNeighborhood I) s =
      algebraMap A (ClosedNeighborhood I) (a * b + (s : A)) := by
    rw [add_mul, one_mul, mul_assoc, h, map_add, map_mul]
  exact isUnit_of_mul_isUnit_left (he.symm ▸ hu)

/-- Localization does not change the closed subscheme. -/
def closedNeighborhoodQuotientIso :
    (A ⧸ I) ≃ₐ[A ⧸ I]
      (ClosedNeighborhood I ⧸ I.map (algebraMap A (ClosedNeighborhood I))) := by
  apply IsLocalization.atUnits (M := Algebra.algebraMapSubmonoid (A ⧸ I)
    (closedNeighborhoodSubmonoid I))
  rintro x ⟨a, ha, rfl⟩
  exact ha

theorem closedNeighborhood_disjoint_iff (p : PrimeSpectrum A) :
    Disjoint (closedNeighborhoodSubmonoid I : Set A) p.asIdeal ↔
      ∃ q : PrimeSpectrum A, p ≤ q ∧ I ≤ q.asIdeal := by
  constructor
  · intro hp
    have hne : p.asIdeal ⊔ I ≠ ⊤ := by
      intro htop
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp
        ((Ideal.eq_top_iff_one _).mp htop)
      have haS : a ∈ closedNeighborhoodSubmonoid I := by
        change IsUnit (Ideal.Quotient.mk I a)
        have he := congrArg (Ideal.Quotient.mk I) hab
        simp only [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero, map_one] at he
        rw [he]
        exact isUnit_one
      exact Set.disjoint_left.mp hp haS ha
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal (p.asIdeal ⊔ I) hne
    exact ⟨⟨q, hq.isPrime⟩,
      show p.asIdeal ≤ q from le_trans le_sup_left hle, le_trans le_sup_right hle⟩
  · rintro ⟨q, hpq, hIq⟩
    apply Set.disjoint_left.mpr
    intro a haS hap
    have hu : IsUnit (Ideal.Quotient.mk I a) := haS
    have huq := hu.map (Ideal.Quotient.factor hIq)
    have hz : Ideal.Quotient.mk q.asIdeal a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hpq hap)
    haveI := q.isPrime
    simp only [Ideal.Quotient.factor_mk, hz, not_isUnit_zero] at huq

theorem closedNeighborhood_spectrum_range :
    Set.range (PrimeSpectrum.comap (algebraMap A (ClosedNeighborhood I))) =
      {p | ∃ q : PrimeSpectrum A, p ≤ q ∧ I ≤ q.asIdeal} := by
  rw [PrimeSpectrum.localization_comap_range (ClosedNeighborhood I)
    (closedNeighborhoodSubmonoid I)]
  ext p
  exact closedNeighborhood_disjoint_iff I p

theorem closedNeighborhood_spectrum_range_specializes :
    Set.range (PrimeSpectrum.comap (algebraMap A (ClosedNeighborhood I))) =
      {p | ∃ q ∈ PrimeSpectrum.zeroLocus (I : Set A), p ⤳ q} := by
  rw [closedNeighborhood_spectrum_range]
  ext p
  simp only [Set.mem_setOf_eq, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
    ← PrimeSpectrum.le_iff_specializes, and_comm]

theorem closedNeighborhood_spectrum_isEmbedding :
    Topology.IsEmbedding (PrimeSpectrum.comap (algebraMap A (ClosedNeighborhood I))) :=
  PrimeSpectrum.localization_comap_isEmbedding (ClosedNeighborhood I)
    (closedNeighborhoodSubmonoid I)

def closedNeighborhoodSpectrumHomeomorph : PrimeSpectrum (ClosedNeighborhood I) ≃ₜ
    {p : PrimeSpectrum A | ∃ q ∈ PrimeSpectrum.zeroLocus (I : Set A), p ⤳ q} :=
  (closedNeighborhood_spectrum_isEmbedding I).toHomeomorph.trans
    (Homeomorph.setCongr (closedNeighborhood_spectrum_range_specializes I))

/-- Every point of the neighborhood specializes to a point of its closed subscheme. -/
theorem closedNeighborhood_specializes_to_closed (p : PrimeSpectrum (ClosedNeighborhood I)) :
    ∃ q ∈ PrimeSpectrum.zeroLocus
      (I.map (algebraMap A (ClosedNeighborhood I)) : Set (ClosedNeighborhood I)), p ⤳ q := by
  obtain ⟨q, hq, hpq⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  refine ⟨⟨q, hq.isPrime⟩, ?_, (PrimeSpectrum.le_iff_specializes _ _).mp hpq⟩
  change I.map (algebraMap A (ClosedNeighborhood I)) ≤ q
  exact (closedNeighborhood_map_le_jacobson I).trans
    (show Ideal.jacobson (⊥ : Ideal (ClosedNeighborhood I)) ≤ q from sInf_le ⟨bot_le, hq⟩)

theorem closedNeighborhoodSubmonoid_eq_primeCompl [I.IsMaximal] :
    closedNeighborhoodSubmonoid I = I.primeCompl := by
  letI := Ideal.Quotient.field I
  ext a
  change IsUnit (Ideal.Quotient.mk I a) ↔ a ∉ I
  rw [isUnit_iff_ne_zero, ne_eq, Ideal.Quotient.eq_zero_iff_mem]

/-- For a maximal ideal this construction is the ordinary local ring. -/
def closedNeighborhoodAtPrimeEquiv [I.IsMaximal] :
    ClosedNeighborhood I ≃ₐ[A] Localization.AtPrime I := by
  haveI : IsLocalization I.primeCompl (ClosedNeighborhood I) := by
    rw [← closedNeighborhoodSubmonoid_eq_primeCompl I]
    infer_instance
  exact IsLocalization.algEquiv I.primeCompl _ _

end Ladic
