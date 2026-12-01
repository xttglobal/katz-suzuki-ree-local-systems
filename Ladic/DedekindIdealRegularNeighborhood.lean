/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeDifferentGenericStalk
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Localization.Away.Basic

/-! Finite ideal generators clear a single denominator outside the original
prime. A nonzero Dedekind ideal therefore has regular principal equations
on principal-open neighborhoods, with no global principalness input. -/
@[expose] public noncomputable section
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem finiteGenerators_clearDenominator {R : Type*} [CommRing R]
    (P : Ideal R) [P.IsPrime] (J : Ideal R) (s : Finset R)
    (h : ∀ x ∈ s, ∃ a ∉ P, a*x ∈ J) :
    ∃ a ∉ P, ∀ x ∈ s, a*x ∈ J := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Ideal.IsPrime.one_notMem inferInstance, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨a, ha, hax⟩ := h x (Finset.mem_insert_self x s)
    obtain ⟨b, hb, hbs⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    refine ⟨a*b, fun hab => (Ideal.IsPrime.mem_or_mem inferInstance hab).elim ha hb, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · simpa only [mul_right_comm a y b] using J.mul_mem_right b hax
    · simpa only [mul_assoc] using J.mul_mem_left a (hbs y hy)

theorem finiteIdeal_clearDenominator {R : Type*} [CommRing R]
    (P : Ideal R) [P.IsPrime] (I J : Ideal R) (hI : I.FG)
    (hl : I.map (algebraMap R (Localization.AtPrime P)) ≤
      J.map (algebraMap R (Localization.AtPrime P))) :
    ∃ a ∉ P, ∀ x ∈ I, a*x ∈ J := by
  classical
  obtain ⟨s, hs⟩ := hI
  have hx : ∀ x ∈ s, ∃ a ∉ P, a*x ∈ J := by
    intro x hx
    have hmem : x ∈ I := hs ▸ Submodule.subset_span hx
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl
      (Localization.AtPrime P) J x).mp (hl (Ideal.mem_map_of_mem _ hmem))
  obtain ⟨a, ha, has⟩ := finiteGenerators_clearDenominator P J s hx
  refine ⟨a, ha, ?_⟩
  intro x hx
  rw [← hs] at hx
  refine Submodule.span_induction (fun x hx => has x hx) (by simp)
    (fun x y _ _ hx hy => by simpa only [mul_add] using J.add_mem hx hy)
    (fun r x _ hx => ?_) hx
  simpa only [smul_eq_mul, mul_left_comm a r x] using J.mul_mem_left r hx

theorem nonzeroIdeal_principalAway_of_principalAtPrime {R : Type*}
    [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≠ ⊥) (P : PrimeSpectrum R)
    (hp : (I.map (algebraMap R (Localization.AtPrime P.asIdeal))).IsPrincipal) :
    ∃ a ∉ P.asIdeal, ∃ g ∈ I, g ≠ 0 ∧
      I.map (algebraMap R (Localization.Away a)) =
        Ideal.span {algebraMap R (Localization.Away a) g} := by
  letI : P.asIdeal.IsPrime := P.isPrime
  let L := Localization.AtPrime P.asIdeal
  let J := I.map (algebraMap R L)
  letI : J.IsPrincipal := hp
  have hj : J ≠ ⊥ := by
    exact (Ideal.map_eq_bot_iff_of_injective
      (IsLocalization.injective L P.asIdeal.primeCompl_le_nonZeroDivisors)).not.mpr hI
  let u := Submodule.IsPrincipal.generator J
  have hu : u ≠ 0 := (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero J).not.mp hj
  obtain ⟨⟨g, s⟩, hgs⟩ := (IsLocalization.mem_map_algebraMap_iff
    P.asIdeal.primeCompl L).mp (Submodule.IsPrincipal.generator_mem J)
  have hg0 : (g : R) ≠ 0 := by
    intro hg
    have hz : u * algebraMap R L s = 0 := by simpa [hg] using hgs
    exact hu ((IsLocalization.map_units L s).mul_left_eq_zero.mp hz)
  have hJ : J = Ideal.span {algebraMap R L (g : R)} := by
    rw [← hgs, Ideal.span_singleton_mul_right_unit (IsLocalization.map_units L s)]
    exact (Ideal.span_singleton_generator J).symm
  have hl : I.map (algebraMap R L) ≤ (Ideal.span {(g : R)}).map (algebraMap R L) := by
    rw [Ideal.map_span, Set.image_singleton]
    exact hJ.le
  obtain ⟨a, ha, hax⟩ := finiteIdeal_clearDenominator P.asIdeal I
    (Ideal.span {(g : R)}) I.fg_of_isNoetherianRing hl
  refine ⟨a, ha, g, g.2, hg0, le_antisymm ?_ ?_⟩
  · rw [← Set.image_singleton, ← Ideal.map_span, Ideal.map_le_iff_le_comap]
    intro x hx
    have hh := Ideal.mem_map_of_mem (algebraMap R (Localization.Away a)) (hax x hx)
    rw [map_mul] at hh
    exact (Ideal.unit_mul_mem_iff_mem _
      (IsLocalization.map_units (Localization.Away a) ⟨a, Submonoid.mem_powers a⟩)).mp hh
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ g.2))

theorem dedekindIdeal_regularAway {R : Type*} [CommRing R] [IsDedekindDomain R]
    (I : Ideal R) (hI : I ≠ ⊥) (P : PrimeSpectrum R) :
    ∃ a ∉ P.asIdeal, ∃ g : Localization.Away a,
      g ∈ nonZeroDivisors (Localization.Away a) ∧
      I.map (algebraMap R (Localization.Away a)) = Ideal.span {g} := by
  letI : P.asIdeal.IsPrime := P.isPrime
  have hp : (I.map (algebraMap R (Localization.AtPrime P.asIdeal))).IsPrincipal := by
    by_cases hP : P.asIdeal = ⊥
    · have ht : I.map (algebraMap R (Localization.AtPrime P.asIdeal)) = ⊤ := by
        rw [← not_ne_iff, IsLocalization.map_algebraMap_ne_top_iff_disjoint P.asIdeal.primeCompl]
        change ¬ Disjoint (↑P.asIdeal)ᶜ (↑I : Set R)
        rw [Set.disjoint_compl_left_iff_subset, SetLike.coe_subset_coe, hP]
        exact fun h => hI (le_antisymm h bot_le)
      rw [ht]
      infer_instance
    · letI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hP
        (Localization.AtPrime P.asIdeal)
      infer_instance
  obtain ⟨a, ha, g, _, hg, hgen⟩ := nonzeroIdeal_principalAway_of_principalAtPrime I hI P hp
  have ha0 : a ≠ 0 := fun h => ha (h ▸ P.asIdeal.zero_mem)
  letI := Localization.Away.isDomain ha0
  have hi := IsLocalization.injective (Localization.Away a)
    (powers_le_nonZeroDivisors_of_noZeroDivisors ha0)
  exact ⟨a, ha, algebraMap R (Localization.Away a) g,
    mem_nonZeroDivisors_of_ne_zero (fun h => hg (hi (h.trans (map_zero _).symm))), hgen⟩

end Ladic
