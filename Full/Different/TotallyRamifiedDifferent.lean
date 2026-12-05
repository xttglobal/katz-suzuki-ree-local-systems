/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Conductor

/-!
# Hilbert's different formula at a totally ramified Galois place

Mathlib-only proof of the statement `TotallyRamifiedDifferentFormula'` below, a verbatim copy
of `Ree.DefiningField.PrymModel.TotallyRamifiedDifferentFormula`
(`ReePrymRamificationDifferentLaw.lean`): Serre, *Local Fields*, IV §1, Prop. 4.

Route (no completions, no localisation of the different):
* the fundamental identity `Ideal.sum_ramification_inertia` makes `w` the only prime over `p`,
  hence `p S = w ^ e`;
* clearing a `p`-unit denominator of `π` gives `x = d π ∈ S` with `d ∈ R \ p`;
* `f = 1` and `v_w(x) = 1` give `S = R[x] + p S`, so by Nakayama some `r ∈ R \ p` lies in the
  conductor of `R[x]`; in particular `K(x) = L`;
* `conductor_mul_differentIdeal` then gives `v_w(𝔇) = v_w(f'(x))`, and since `L/K` is
  Galois, `f'(x) = ∏_{g ≠ 1} (x - g x) = ∏_{g ≠ 1} d (π - g π)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Full.Different

open IsDedekindDomain Module Polynomial WithZero

/-- Verbatim copy of `Ree.DefiningField.PrymModel.TotallyRamifiedDifferentFormula`. -/
def TotallyRamifiedDifferentFormula' : Prop := by
  classical
  exact ∀ {R S K L : Type} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Algebra R S] [Module.IsTorsionFree R S] [Module.Finite R S]
    [Field K] [Field L] [Algebra K L] [Algebra R K] [IsFractionRing R K] [Algebra R L]
    [IsScalarTower R K L] [Algebra S L] [IsFractionRing S L] [IsScalarTower R S L]
    [FiniteDimensional K L] [IsGalois K L] [Fintype (L ≃ₐ[K] L)] [DecidableEq (L ≃ₐ[K] L)]
    (p : HeightOneSpectrum R) (w : HeightOneSpectrum S),
    w.asIdeal.LiesOver p.asIdeal → p.asIdeal.ramificationIdx' w.asIdeal = finrank K L →
    p.asIdeal.inertiaDeg' w.asIdeal = 1 →
    ∀ π : L, (w.valuation L).IsUniformizer π →
      (multiplicity w.asIdeal (differentIdeal R S) : ℤ) =
        ∑ g ∈ (Finset.univ.erase (1 : L ≃ₐ[K] L)),
          -WithZero.log (w.valuation L (g π-π))

/-- Nakayama: if `S = N + p S` for an `R`-submodule `N` of the finite `R`-algebra `S`, then some
`r ≡ 1 mod p` satisfies `r S ⊆ N`. -/
theorem exists_smul_mem_of_mem_sup_map {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] (p : Ideal R) (N : Submodule R S)
    (h : ∀ s : S, s ∈ N ⊔ (p.map (algebraMap R S)).restrictScalars R) :
    ∃ r : R, r - 1 ∈ p ∧ ∀ s : S, r • s ∈ N := by
  have hin : (⊤ : Submodule R (S ⧸ N)) ≤ p • (⊤ : Submodule R (S ⧸ N)) := by
    rintro m -
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective N m
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (h s)
    rw [← Ideal.smul_top_eq_map] at hb
    have hb' : N.mkQ b ∈ p • (⊤ : Submodule R (S ⧸ N)) := by
      have := Submodule.mem_map_of_mem (f := N.mkQ) hb
      rw [Submodule.map_smul''] at this
      exact Submodule.smul_mono le_rfl le_top this
    have ha' : (Submodule.Quotient.mk a : S ⧸ N) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr ha
    simpa [ha'] using hb'
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul p
    (⊤ : Submodule R (S ⧸ N)) Module.Finite.fg_top hin
  refine ⟨r, hr, fun s => ?_⟩
  have := hr' (Submodule.Quotient.mk s) trivial
  rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this

/-- `-log` turns a finite product of nonzero elements of `ℤᵐ⁰` into a sum. -/
theorem neg_log_prod {ι : Type*} (s : Finset ι) (f : ι → ℤᵐ⁰) (hf : ∀ i ∈ s, f i ≠ 0) :
    -WithZero.log (∏ i ∈ s, f i) = ∑ i ∈ s, -WithZero.log (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, WithZero.log_mul (hf a (by simp))
      (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (by simp [hi])), neg_add,
      ih fun i hi => hf i (by simp [hi])]

section Setup

variable {R S K L : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Algebra R S] [Module.IsTorsionFree R S] [Module.Finite R S]
    [Field K] [Field L] [Algebra K L] [Algebra R K] [IsFractionRing R K] [Algebra R L]
    [IsScalarTower R K L] [Algebra S L] [IsFractionRing S L] [IsScalarTower R S L]
    [FiniteDimensional K L]

variable (K L) in
/-- If `e f = [L : K]` at `w | p`, then `w` is the only prime of `S` over `p`. -/
theorem eq_of_mem_primesOverFinset (p : HeightOneSpectrum R) (w : HeightOneSpectrum S)
    [w.asIdeal.LiesOver p.asIdeal]
    (h : p.asIdeal.ramificationIdx' w.asIdeal * p.asIdeal.inertiaDeg' w.asIdeal = finrank K L) :
    ∀ P ∈ IsDedekindDomain.primesOverFinset p.asIdeal S, P = w.asIdeal := by
  classical
  haveI := p.isMaximal
  have hsum := Ideal.sum_ramification_inertia (R := R) S K L (p := p.asIdeal) p.ne_bot
  have hw : w.asIdeal ∈ IsDedekindDomain.primesOverFinset p.asIdeal S :=
    (IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot S).mpr ⟨w.isPrime, inferInstance⟩
  rw [← Finset.add_sum_erase _ _ hw, h] at hsum
  have h0 : ∑ P ∈ (IsDedekindDomain.primesOverFinset p.asIdeal S).erase w.asIdeal,
      p.asIdeal.ramificationIdx' P * p.asIdeal.inertiaDeg' P = 0 := by omega
  intro P hP
  by_contra hne
  rw [Finset.sum_eq_zero_iff] at h0
  have h1 := h0 P (Finset.mem_erase.mpr ⟨hne, hP⟩)
  obtain ⟨hPprime, hPlies⟩ := (IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot S).mp hP
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver P p.ne_bot h2
  · exact Ideal.inertiaDeg'_ne_zero p.asIdeal P h2

/-- If `w` is the only prime over `p`, then `p S = w ^ e`. -/
theorem map_eq_pow_ramificationIdx' (p : HeightOneSpectrum R) (w : HeightOneSpectrum S)
    (huniq : ∀ P ∈ IsDedekindDomain.primesOverFinset p.asIdeal S, P = w.asIdeal) :
    p.asIdeal.map (algebraMap R S) = w.asIdeal ^ p.asIdeal.ramificationIdx' w.asIdeal := by
  classical
  have hne : p.asIdeal.map (algebraMap R S) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot p.ne_bot
  rw [Ideal.IsDedekindDomain.ramificationIdx'_eq_factors_count hne w.isPrime w.ne_bot]
  obtain ⟨c, hc⟩ : ∃ c, UniqueFactorizationMonoid.factors (p.asIdeal.map (algebraMap R S)) =
      Multiset.replicate c w.asIdeal :=
    ⟨_, Multiset.eq_replicate_of_mem fun P hP => huniq P (Multiset.mem_toFinset.mpr hP)⟩
  have hassoc := UniqueFactorizationMonoid.factors_prod hne
  rw [hc, Multiset.prod_replicate, associated_iff_eq] at hassoc
  rw [hc, Multiset.count_replicate_self]
  exact hassoc.symm

/-- `f = 1`: every element of `S` is congruent to an element of `R` modulo `w`. -/
theorem exists_sub_mem_of_inertiaDeg'_eq_one (p : HeightOneSpectrum R) (w : HeightOneSpectrum S)
    [w.asIdeal.LiesOver p.asIdeal] (hf : p.asIdeal.inertiaDeg' w.asIdeal = 1) (s : S) :
    ∃ r : R, s - algebraMap R S r ∈ w.asIdeal := by
  haveI := p.isMaximal
  letI := Ideal.Quotient.field p.asIdeal
  rw [Ideal.inertiaDeg'_algebraMap] at hf
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : S ⧸ w.asIdeal) one_ne_zero).mp hf
    (Ideal.Quotient.mk _ s)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨r, ?_⟩
  rw [← Ideal.Quotient.eq, ← hc, Algebra.smul_def, mul_one]
  rfl

/-- Expansion in powers of `x` when `f = 1` and `v_w(x) = 1`. -/
theorem exists_mem_adjoin_sub_mem_pow (w : HeightOneSpectrum S)
    (hres : ∀ s : S, ∃ r : R, s - algebraMap R S r ∈ w.asIdeal)
    (x : S) (hx : w.intValuation x = exp (-1 : ℤ)) (N : ℕ) (s : S) :
    ∃ a ∈ Algebra.adjoin R {x}, s - a ∈ w.asIdeal ^ N := by
  have hxw : x ∈ w.asIdeal := by
    rw [← w.intValuation_lt_one_iff_mem, hx]; decide
  have key : ∀ k : ℕ, ∃ a ∈ Algebra.adjoin R {x}, ∃ u : S, s - a - x ^ k * u ∈ w.asIdeal ^ N := by
    intro k
    induction k with
    | zero => exact ⟨0, zero_mem _, s, by simp⟩
    | succ k ih =>
      obtain ⟨a, ha, u, hu⟩ := ih
      obtain ⟨r, hr⟩ := hres u
      have hle : w.intValuation (u - algebraMap R S r) ≤ w.intValuation x := by
        rw [hx]; simpa using (w.intValuation_le_pow_iff_mem _ 1).mpr (by simpa using hr)
      obtain ⟨y, hy⟩ := w.exists_intValuation_mul_sub_lt hle (Multiplicative.ofAdd (-(N : ℤ)))
      refine ⟨a + algebraMap R S r * x ^ k, add_mem ha (Subalgebra.mul_mem _
        (Subalgebra.algebraMap_mem _ r) (Subalgebra.pow_mem _
          (Algebra.self_mem_adjoin_singleton R x) k)), y, ?_⟩
      have hy' : u - algebraMap R S r - y * x ∈ w.asIdeal ^ N :=
        (w.intValuation_le_pow_iff_mem _ N).mp hy.le
      have := add_mem hu (Ideal.mul_mem_left _ (x ^ k) hy')
      convert this using 1
      ring
  obtain ⟨a, ha, u, hu⟩ := key N
  refine ⟨a, ha, ?_⟩
  have : x ^ N * u ∈ w.asIdeal ^ N := Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hxw N)
  simpa using add_mem hu this

/-- If `p S = w ^ e` then every `y ∈ L` with `v_w(y) ≤ 1` has a denominator in `R \ p`. -/
theorem exists_algebraMap_eq_mul (p : HeightOneSpectrum R) (w : HeightOneSpectrum S)
    (hpow : p.asIdeal.map (algebraMap R S) = w.asIdeal ^ p.asIdeal.ramificationIdx' w.asIdeal)
    (y : L) (hy : w.valuation L y ≤ 1) :
    ∃ r : R, r ∉ p.asIdeal ∧ ∃ z : S, algebraMap S L z = algebraMap R L r * y := by
  obtain ⟨n, ⟨d, hd⟩, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer y hy
  have hdw : d ∉ w.asIdeal := hd
  have htop : Ideal.span {d} ⊔ p.asIdeal.map (algebraMap R S) = ⊤ := by
    rw [hpow]
    apply Ideal.sup_pow_eq_top
    by_contra hne
    have := w.isMaximal.eq_of_le hne le_sup_right
    apply hdw
    rw [this]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self d)
  obtain ⟨r, hr1, hr⟩ := exists_smul_mem_of_mem_sup_map p.asIdeal
    ((Ideal.span {d}).restrictScalars R) fun s => by
      have hs : s ∈ Ideal.span {d} ⊔ p.asIdeal.map (algebraMap R S) := htop ▸ Submodule.mem_top
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hs
      exact Submodule.add_mem_sup ha hb
  have hrp : r ∉ p.asIdeal := by
    intro h
    have h1 := p.asIdeal.sub_mem h hr1
    rw [sub_sub_cancel] at h1
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hr 1)
  refine ⟨r, hrp, t * n, ?_⟩
  have htd : algebraMap S L (t * d) = algebraMap R L r := by
    rw [ht, Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply]
  rw [map_mul, ← hnd, ← htd, map_mul]
  ring

/-- Nakayama: `S = R[x] + p S`, so some `r ∈ R \ p` lies in the conductor of `R[x]`. -/
theorem exists_mul_mem_adjoin (p : HeightOneSpectrum R) (w : HeightOneSpectrum S)
    (hpow : p.asIdeal.map (algebraMap R S) = w.asIdeal ^ p.asIdeal.ramificationIdx' w.asIdeal)
    (hres : ∀ s : S, ∃ r : R, s - algebraMap R S r ∈ w.asIdeal)
    (x : S) (hx : w.intValuation x = exp (-1 : ℤ)) :
    ∃ r : R, r ∉ p.asIdeal ∧ ∀ s : S, algebraMap R S r * s ∈ Algebra.adjoin R {x} := by
  obtain ⟨r, hr1, hr⟩ := exists_smul_mem_of_mem_sup_map p.asIdeal
    (Subalgebra.toSubmodule (Algebra.adjoin R {x})) fun s => by
      obtain ⟨a, ha, hsa⟩ :=
        exists_mem_adjoin_sub_mem_pow w hres x hx (p.asIdeal.ramificationIdx' w.asIdeal) s
      rw [← hpow] at hsa
      exact Submodule.mem_sup.mpr ⟨a, ha, s - a, hsa, add_sub_cancel a s⟩
  have hrp : r ∉ p.asIdeal := by
    intro h
    have h1 := p.asIdeal.sub_mem h hr1
    rw [sub_sub_cancel] at h1
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  refine ⟨r, hrp, fun s => ?_⟩
  have := hr s
  rwa [Algebra.smul_def] at this

end Setup

/-- Over a Galois extension `L/K` generated by `x`, `f'(x) = ∏_{g ≠ 1} (x - g x)` for the minimal
polynomial `f` of `x`. -/
theorem aeval_derivative_minpoly_eq_prod {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [Fintype (L ≃ₐ[K] L)] [DecidableEq (L ≃ₐ[K] L)]
    (x : L) (hx : IntermediateField.adjoin K {x} = ⊤) :
    aeval x (derivative (minpoly K x)) = ∏ g ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), (x - g x) := by
  classical
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hinj : Function.Injective (fun g : L ≃ₐ[K] L => g x) := by
    intro g h hgh
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top (s := {x})
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hx,
        IntermediateField.top_toSubalgebra]
    · intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact hgh
  set Sx : Multiset L := (Finset.univ : Finset (L ≃ₐ[K] L)).val.map (fun g => g x) with hSx
  have hmon := (minpoly.monic hint).map (algebraMap K L)
  have hmap : (minpoly K x).map (algebraMap K L) = (Sx.map fun a => X - C a).prod := by
    apply eq_of_monic_of_dvd_of_natDegree_le
    · exact monic_multiset_prod_of_monic _ (fun a => X - C a) fun a _ => monic_X_sub_C a
    · exact hmon
    · rw [Multiset.prod_X_sub_C_dvd_iff_le_roots hmon.ne_zero,
        Multiset.le_iff_subset (Finset.univ.nodup.map hinj)]
      intro a ha
      obtain ⟨g, -, rfl⟩ := Multiset.mem_map.mp ha
      rw [mem_roots hmon.ne_zero, IsRoot, eval_map_algebraMap, aeval_algHom_apply, minpoly.aeval,
        map_zero]
    · apply le_of_eq
      rw [natDegree_multiset_prod_X_sub_C_eq_card, (minpoly.monic hint).natDegree_map,
        Multiset.card_map, Finset.card_val, Finset.card_univ, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank, ← IntermediateField.adjoin.finrank hint, hx,
        IntermediateField.finrank_top']
  have hmem : x ∈ Sx := Multiset.mem_map.mpr ⟨1, Finset.mem_univ _, rfl⟩
  rw [aeval_def, eval₂_eq_eval_map, ← derivative_map, hmap,
    eval_multiset_prod_X_sub_C_derivative hmem]
  have : Sx.erase x = (Finset.univ.erase (1 : L ≃ₐ[K] L)).val.map (fun g => g x) := by
    rw [Finset.erase_val, Multiset.map_erase _ hinj]
    rfl
  rw [this, Multiset.map_map]
  rfl

/-- **Hilbert's different formula** at a totally ramified Galois place (Serre, *Local Fields*,
IV §1, Prop. 4): if `w | p` has `e = [L : K]` and `f = 1`, and `π` is a uniformizer of `w`, then
`v_w(𝔇_{S/R}) = ∑_{g ≠ 1} v_w(g π - π)`. -/
theorem multiplicity_differentIdeal_eq_sum {R S K L : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S]
    [Algebra R S] [Module.IsTorsionFree R S] [Module.Finite R S]
    [Field K] [Field L] [Algebra K L] [Algebra R K] [IsFractionRing R K] [Algebra R L]
    [IsScalarTower R K L] [Algebra S L] [IsFractionRing S L] [IsScalarTower R S L]
    [FiniteDimensional K L] [IsGalois K L] [Fintype (L ≃ₐ[K] L)] [DecidableEq (L ≃ₐ[K] L)]
    (p : HeightOneSpectrum R) (w : HeightOneSpectrum S) [w.asIdeal.LiesOver p.asIdeal]
    (he : p.asIdeal.ramificationIdx' w.asIdeal = finrank K L)
    (hf : p.asIdeal.inertiaDeg' w.asIdeal = 1)
    (π : L) (hπ : (w.valuation L).IsUniformizer π) :
    (multiplicity w.asIdeal (differentIdeal R S) : ℤ) =
      ∑ g ∈ (Finset.univ.erase (1 : L ≃ₐ[K] L)), -WithZero.log (w.valuation L (g π - π)) := by
  classical
  have huniq := eq_of_mem_primesOverFinset K L p w (by rw [he, hf, mul_one])
  have hpow := map_eq_pow_ramificationIdx' p w huniq
  have hres := exists_sub_mem_of_inertiaDeg'_eq_one p w hf
  -- `v_w(π) = 1`
  have hvπ : w.valuation L π = exp (-1 : ℤ) := by
    rw [hπ.val, Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (w.valuation_surjective L)]
    rfl
  -- `x = d π ∈ S` with `d ∈ R \ p`
  obtain ⟨d, hdp, x, hx⟩ := exists_algebraMap_eq_mul p w hpow π (by rw [hvπ]; decide)
  have hnotin : ∀ a : R, a ∉ p.asIdeal → algebraMap R S a ∉ w.asIdeal := by
    intro a ha h
    apply ha
    rw [Ideal.LiesOver.over (P := w.asIdeal) (p := p.asIdeal)]
    exact h
  have hvd : w.valuation L (algebraMap R L d) = 1 := by
    rw [IsScalarTower.algebraMap_apply R S L, w.valuation_of_algebraMap,
      w.intValuation_eq_one_iff_mem_primeCompl]
    exact hnotin d hdp
  have hvx : w.intValuation x = exp (-1 : ℤ) := by
    rw [← w.valuation_of_algebraMap (K := L)]
    change w.valuation L (algebraMap S L x) = _
    rw [hx, map_mul, hvd, hvπ, one_mul]
  -- some `r ∈ R \ p` lies in the conductor of `R[x]`
  obtain ⟨r, hrp, hr⟩ := exists_mul_mem_adjoin p w hpow hres x hvx
  set xL := algebraMap S L x with hxL_def
  -- `K(x) = L`
  have hxL : IntermediateField.adjoin K {xL} = ⊤ := by
    set F := IntermediateField.adjoin K {xL}
    have h1 : ∀ z ∈ Algebra.adjoin R {x}, algebraMap S L z ∈ F := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem a ha =>
        rw [Set.mem_singleton_iff.mp ha]
        exact IntermediateField.mem_adjoin_simple_self K _
      | algebraMap a =>
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R K L]
        exact F.algebraMap_mem _
      | add a b _ _ ha hb => rw [map_add]; exact F.add_mem ha hb
      | mul a b _ _ ha hb => rw [map_mul]; exact F.mul_mem ha hb
    have hr0 : algebraMap R K r ≠ 0 := by
      intro h0
      apply hrp
      rw [(IsFractionRing.injective R K).eq_iff.mp (h0.trans (map_zero _).symm)]
      exact zero_mem _
    have hS : ∀ s : S, algebraMap S L s ∈ F := by
      intro s
      have h2 := h1 _ (hr s)
      rw [map_mul, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R K L] at h2
      have h3 := F.mul_mem (F.inv_mem (F.algebraMap_mem (algebraMap R K r))) h2
      rwa [inv_mul_cancel_left₀ ((_root_.map_ne_zero _).mpr hr0)] at h3
    refine eq_top_iff.mpr fun y _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S) y
    exact F.div_mem (hS a) (hS b)
  have hint : IsIntegral K xL := Algebra.IsIntegral.isIntegral xL
  have hadj : Algebra.adjoin K {xL} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hxL,
      IntermediateField.top_toSubalgebra]
  -- conductor times different
  have hcd := conductor_mul_differentIdeal R K L x hadj
  set Δ := aeval x (derivative (minpoly R x)) with hΔ
  have hAx : IsIntegral R x := Algebra.IsIntegral.isIntegral x
  have hΔL : algebraMap S L Δ = aeval xL (derivative (minpoly K xL)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions K L hAx, derivative_map,
      aeval_map_algebraMap, aeval_algebraMap_apply]
  have hprod := aeval_derivative_minpoly_eq_prod xL hxL
  have hfac : ∀ g : L ≃ₐ[K] L, xL - g xL = algebraMap R L d * (π - g π) := by
    intro g
    rw [hx, map_mul, IsScalarTower.algebraMap_apply R K L, AlgEquiv.commutes]
    ring
  have hsep : aeval xL (derivative (minpoly K xL)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K xL).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have hΔ0 : Δ ≠ 0 := by
    intro h0
    apply hsep
    rw [← hΔL, h0, map_zero]
  have hfac0 : ∀ g ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), w.valuation L (π - g π) ≠ 0 := by
    intro g hg
    rw [hprod] at hsep
    have := Finset.prod_ne_zero_iff.mp hsep g hg
    rw [hfac g] at this
    rw [Ne, Valuation.zero_iff]
    exact right_ne_zero_of_mul this
  -- the valuation of `Δ`
  have hvΔ : w.valuation L (algebraMap S L Δ) =
      ∏ g ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), w.valuation L (π - g π) := by
    rw [hΔL, hprod, map_prod]
    refine Finset.prod_congr rfl fun g _ => ?_
    rw [hfac g, map_mul, hvd, one_mul]
  -- multiplicities
  have hCw : ¬ w.asIdeal ∣ conductor R x := by
    rw [Ideal.dvd_iff_le]
    intro hle
    exact hnotin r hrp (hle ((mem_conductor_iff).mpr (hr ·)))
  have hspan : Ideal.span {Δ} ≠ 0 := by
    rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hmult : multiplicity w.asIdeal (Ideal.span {Δ}) =
      multiplicity w.asIdeal (differentIdeal R S) := by
    rw [← hcd] at hspan ⊢
    rw [multiplicity_mul w.prime (FiniteMultiplicity.of_prime_left w.prime hspan),
      multiplicity_eq_zero.mpr hCw, zero_add]
  have hval : w.valuation L (algebraMap S L Δ) =
      exp (-(multiplicity w.asIdeal (differentIdeal R S) : ℤ)) := by
    rw [w.valuation_of_algebraMap, w.intValuation_eq_exp_neg_multiplicity hΔ0, hmult]
  calc (multiplicity w.asIdeal (differentIdeal R S) : ℤ)
      = -WithZero.log (w.valuation L (algebraMap S L Δ)) := by rw [hval, log_exp, neg_neg]
    _ = ∑ g ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), -WithZero.log (w.valuation L (π - g π)) := by
      rw [hvΔ, neg_log_prod _ _ hfac0]
    _ = _ := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Valuation.map_sub_swap]

/-- The library's hypothesis `TotallyRamifiedDifferentFormula` (verbatim copy), proved. -/
theorem totallyRamifiedDifferentFormula' : TotallyRamifiedDifferentFormula' := by
  intro R S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p w hlo he hf π hπ
  exact multiplicity_differentIdeal_eq_sum p w he hf π hπ

end Full.Different

#print axioms Full.Different.multiplicity_differentIdeal_eq_sum
#print axioms Full.Different.totallyRamifiedDifferentFormula'
