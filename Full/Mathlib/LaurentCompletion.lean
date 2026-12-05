/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeSignedCompletionTheory
import Suzuki.LocalField
import Full.Mathlib.CompletedAlgebraicClosure

/-!
# `Katz.LaurentCompletionTheory`, proved

Let `k` be algebraically closed, `F = k((t))`, `w : Valuation F ℝ≥0` equivalent to the `t`-adic
valuation, and `A` an algebraically closed algebraic extension of `F`.

* (a) `completeSpace_base` : `F` is complete for `|x| = w x` (`Base w = WithAbs (absVal w)`), by
  comparing the `w`-metric with Mathlib's `Valued` uniformity of `LaurentSeries`.
* `A` is normed by the spectral norm over the complete field `Base w`; `ΩL w A` is its completion.
  It is algebraically closed by `CompletionAlgClosed.isAlgClosed_of_denseRange` (any
  characteristic).
* (b) `laurent_unique` : uniqueness of the extension of `w` to any algebraic extension
  (`spectralNorm_unique_field_norm_ext`); this is the `unique` field.
* (c) `extendsAut` : every `F`-automorphism of `A` is a spectral-norm isometry
  (`spectralNorm_eq_of_equiv`) and extends to the completion (`Completion.mapRingEquiv`).
* (d) `residueEquiv` : the residue field of `ΩL w A` is `k`: an element of norm `≤ 1` in `A` has a
  minimal polynomial with integral coefficients (`spectralValue_le_one_iff`), whose reduction splits
  over `k`; the ultrametric product formula gives a constant at distance `< 1`.

Main result: `Katz.laurentCompletionTheory : LaurentCompletionTheory`, with no hypothesis.
-/

noncomputable section

open Polynomial Filter Topology CompletedAlgClosure
open scoped LaurentSeries WithZero NNReal

namespace LaurentComp

variable {k : Type} [Field k]


/-! ### (a) completeness of `F` for `w` -/

section Complete

variable (w : Valuation (LaurentSeries k) ℝ≥0)
  (hw : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).IsEquiv w)
include hw

theorem lt_iff (x y : (LaurentSeries k)) :
    (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰) x < Valued.v y ↔ w x < w y := by
  rw [← not_le, ← not_le, hw y x]

omit hw in
theorem t_pos : 0 < w (Suzuki.localParameter k) := by
  rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]
  exact Suzuki.localParameter_ne_zero k

theorem t_lt_one : w (Suzuki.localParameter k) < 1 := by
  rw [← map_one w, ← lt_iff w hw, map_one]
  have := Suzuki.localParameter_pow_valuation k 1
  rw [pow_one] at this
  rw [this, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

omit hw in
theorem w_pow (n : ℕ) : w (Suzuki.localParameter k ^ n) = w (Suzuki.localParameter k) ^ n :=
  map_pow _ _ _

/-- `F → Base w` is continuous at `0` (hence uniformly continuous). -/
theorem uniformContinuous_toBase :
    UniformContinuous (WithAbs.equiv (absVal w)).symm := by
  refine uniformContinuous_of_continuousAt_zero (WithAbs.equiv (absVal w)).symm.toRingHom ?_
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
  intro ε hε
  set c : ℝ := (w (Suzuki.localParameter k) : ℝ)
  have hc0 : 0 < c := by exact_mod_cast t_pos w
  have hc1 : c < 1 := by exact_mod_cast t_lt_one w hw
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hc1
  have hne : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).restrict (Suzuki.localParameter k ^ n) ≠ 0 := by
    rw [Ne, Valuation.restrict_eq_zero_iff, Valuation.zero_iff]
    exact pow_ne_zero _ (Suzuki.localParameter_ne_zero k)
  rw [Filter.Eventually, Valued.mem_nhds_zero]
  refine ⟨Units.mk0 _ hne, fun x hx => ?_⟩
  simp only [Set.mem_setOf_eq, Units.val_mk0, Valuation.restrict_lt_iff] at hx
  rw [lt_iff w hw] at hx
  simp only [Set.mem_setOf_eq, dist_zero_right]
  change ((w x : ℝ)) < ε
  calc (w x : ℝ) < (w (Suzuki.localParameter k ^ n) : ℝ) := by exact_mod_cast hx
    _ = c ^ n := by rw [w_pow w]; push_cast; rfl
    _ < ε := hn

/-- `Base w → F` is continuous at `0` (hence uniformly continuous). -/
theorem uniformContinuous_ofBase :
    UniformContinuous (WithAbs.equiv (absVal w)) := by
  refine uniformContinuous_of_continuousAt_zero (WithAbs.equiv (absVal w)).toRingHom ?_
  rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero (LaurentSeries k) ℤᵐ⁰).tendsto_right_iff]
  intro γ _
  obtain ⟨r, s, hr, hs, hrs⟩ := Valuation.exists_div_eq_of_unit (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰) γ
  have hr' : 0 < w r := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff, ← Valuation.zero_iff (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰)]
    exact hr.ne'
  have hs' : 0 < w s := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff, ← Valuation.zero_iff (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰)]
    exact hs.ne'
  rw [Metric.eventually_nhds_iff]
  refine ⟨(w r : ℝ) / (w s : ℝ), by positivity, fun y hy => ?_⟩
  rw [dist_zero_right] at hy
  change (w y.ofAbs : ℝ) < _ at hy
  have h1 : w (y.ofAbs * s) < w r := by
    rw [map_mul]
    have : (w y.ofAbs : ℝ) * w s < w r := by
      rwa [lt_div_iff₀ (by exact_mod_cast hs')] at hy
    exact_mod_cast this
  rw [← lt_iff w hw] at h1
  simp only [Set.mem_setOf_eq, ← hrs]
  rw [lt_div_iff₀ ((Valuation.restrict_pos_iff _ s).mpr hs), ← map_mul,
    Valuation.restrict_lt_iff]
  exact h1

/-- **(a)** `F` is complete for the real valuation `w`. -/
theorem completeSpace_base : CompleteSpace (Base w) := by
  let e : Base w ≃ᵤ (LaurentSeries k) :=
    { toEquiv := (WithAbs.equiv (absVal w)).toEquiv
      uniformContinuous_toFun := uniformContinuous_ofBase w hw
      uniformContinuous_invFun := uniformContinuous_toBase w hw }
  exact e.completeSpace_iff.2 inferInstance

end Complete

theorem one_le_multiset_prod {ι : Type*} (s : Multiset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    nlinarith

/-! ### Normed structures -/

theorem isAlgebraic_base (w : Valuation (LaurentSeries k) ℝ≥0) (L : Type) [Field L]
    [Algebra (LaurentSeries k) L] [Algebra.IsAlgebraic (LaurentSeries k) L] :
    Algebra.IsAlgebraic (Base w) L := by
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp, hx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := LaurentSeries k) x
  refine ⟨p.map (WithAbs.equiv (absVal w)).symm.toRingHom,
    (Polynomial.map_ne_zero_iff (WithAbs.equiv (absVal w)).symm.injective).mpr hp, ?_⟩
  rw [aeval_def, eval₂_map]
  rw [aeval_def] at hx
  exact hx

section Instances

variable (w : Valuation (LaurentSeries k) ℝ≥0)
  [hF : Fact ((Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).IsEquiv w)]

instance : NontriviallyNormedField (Base w) :=
  NontriviallyNormedField.ofNormNeOne
    ⟨WithAbs.toAbs (absVal w) (Suzuki.localParameter k),
      by rw [Ne, WithAbs.toAbs_eq_zero]; exact Suzuki.localParameter_ne_zero k,
      by
        change ((w (Suzuki.localParameter k) : ℝ)) ≠ 1
        exact_mod_cast (t_lt_one w hF.out).ne⟩

instance : CompleteSpace (Base w) := completeSpace_base w hF.out

variable (A : Type) [Field A] [Algebra (LaurentSeries k) A]
  [Algebra.IsAlgebraic (LaurentSeries k) A]

/-- `A`, to be normed by the spectral norm over `Base w`. -/
@[nolint unusedArguments]
def NA (_w : Valuation (LaurentSeries k) ℝ≥0) (A : Type) : Type := A

instance : Field (NA w A) := inferInstanceAs (Field A)
instance : Algebra (LaurentSeries k) (NA w A) := inferInstanceAs (Algebra (LaurentSeries k) A)
instance : Algebra (Base w) (NA w A) := inferInstanceAs (Algebra (Base w) A)
instance : Algebra.IsAlgebraic (Base w) (NA w A) := isAlgebraic_base w A
instance : NormedField (NA w A) := spectralNorm.normedField (Base w) (NA w A)
instance : NormedAlgebra (Base w) (NA w A) := spectralNorm.normedAlgebra _ _
instance : IsUltrametricDist (NA w A) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K := Base w) (L := NA w A))
instance [IsAlgClosed A] : IsAlgClosed (NA w A) := inferInstanceAs (IsAlgClosed A)

/-- The identity `A → NA w A`. -/
def toNA : A →+* NA w A where
  toFun x := x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem norm_algebraMap_NA (x : LaurentSeries k) :
    ‖algebraMap (LaurentSeries k) (NA w A) x‖ = w x := by
  change ‖algebraMap (Base w) (NA w A) (WithAbs.toAbs (absVal w) x)‖ = _
  exact spectralNorm_extends _

/-- The completed algebraic closure. -/
abbrev ΩL := UniformSpace.Completion (NA w A)

instance : IsUltrametricDist (ΩL w A) := IsUltrametricDist.of_normedAlgebra (NA w A)

instance [IsAlgClosed A] : IsAlgClosed (ΩL w A) :=
  CompletionAlgClosed.isAlgClosed_of_denseRange (K := NA w A)
    UniformSpace.Completion.denseRange_coe

/-- Its valuation (the norm). -/
def valueL : Valuation (ΩL w A) ℝ≥0 := NormedField.valuation

theorem valueL_apply (y : ΩL w A) : (valueL w A y : ℝ) = ‖y‖ := rfl

/-- The embedding `A → ΩL w A`. -/
def embedL : A →+* ΩL w A :=
  (UniformSpace.Completion.coeRingHom : NA w A →+* ΩL w A).comp (toNA w A)

theorem onBase (x : LaurentSeries k) :
    valueL w A (embedL w A (algebraMap (LaurentSeries k) A x)) = w x := by
  apply NNReal.eq
  rw [valueL_apply]
  change ‖((algebraMap (LaurentSeries k) (NA w A) x : NA w A) : ΩL w A)‖ = _
  rw [UniformSpace.Completion.norm_coe, norm_algebraMap_NA]

/-! ### (c) automorphisms -/

/-- An `F`-automorphism of `A`, viewed over `Base w`. -/
def autNA (g : A ≃ₐ[LaurentSeries k] A) : NA w A ≃ₐ[Base w] NA w A where
  toFun := g
  invFun := g.symm
  left_inv := g.left_inv
  right_inv := g.right_inv
  map_mul' := g.map_mul
  map_add' := g.map_add
  commutes' b := g.commutes b.ofAbs

theorem norm_autNA (g : A ≃ₐ[LaurentSeries k] A) (x : NA w A) : ‖autNA w A g x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv (autNA w A g) x).symm

theorem norm_autNA_symm (g : A ≃ₐ[LaurentSeries k] A) (x : NA w A) :
    ‖(autNA w A g).symm x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv (autNA w A g).symm x).symm

/-- **(c)** Every `F`-automorphism of `A` extends to an isometric automorphism of `ΩL w A`. -/
theorem extendsAut (g : A ≃ₐ[LaurentSeries k] A) :
    ∃ σ : ΩL w A ≃+* ΩL w A, (∀ x, σ (embedL w A x) = embedL w A (g x)) ∧
      (∀ x, valueL w A (σ x) = valueL w A x) := by
  have hi : Isometry (autNA w A g).toRingEquiv :=
    AddMonoidHomClass.isometry_of_norm _ (fun x => norm_autNA w A g x)
  have hi' : Isometry (autNA w A g).toRingEquiv.symm :=
    AddMonoidHomClass.isometry_of_norm _ (fun x => norm_autNA_symm w A g x)
  refine ⟨UniformSpace.Completion.mapRingEquiv _ hi.continuous hi'.continuous, fun x => ?_,
    fun y => ?_⟩
  · change UniformSpace.Completion.mapRingHom _ hi.continuous ((toNA w A x : NA w A) : ΩL w A) = _
    rw [UniformSpace.Completion.mapRingHom_coe]
    rfl
  · apply NNReal.eq
    rw [valueL_apply, valueL_apply]
    change ‖UniformSpace.Completion.map (autNA w A g) y‖ = ‖y‖
    refine UniformSpace.Completion.induction_on y
      (isClosed_eq (continuous_norm.comp UniformSpace.Completion.continuous_map) continuous_norm)
      (fun a => ?_)
    rw [UniformSpace.Completion.map_coe (f := autNA w A g)
      (hi.uniformContinuous : UniformContinuous (autNA w A g)), UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe]
    exact norm_autNA w A g a

/-! ### (d) the residue field -/

theorem algebraMap_coeff (c : k) (n : ℤ) :
    (algebraMap k (LaurentSeries k) c).coeff n = if n = 0 then c else 0 := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases h : n = 0 <;> simp [h]

omit hF in
/-- Residue field of `F` for `w` is `k`: an element of `w`-value `≤ 1` is congruent to the constant
term of its expansion. -/
theorem exists_const_sub_lt (x : LaurentSeries k) (hx : w x ≤ 1)
    (hw : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).IsEquiv w) :
    w (x - algebraMap k (LaurentSeries k) (x.coeff 0)) < 1 := by
  have h1 : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰) x ≤ WithZero.exp (-(0 : ℤ)) := by
    rw [neg_zero, WithZero.exp_zero, ← map_one (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰),
      hw x 1, map_one]
    exact hx
  rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero] at h1
  have h2 : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰)
      (x - algebraMap k (LaurentSeries k) (x.coeff 0)) ≤ WithZero.exp (-(1 : ℤ)) := by
    rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    rw [HahnSeries.coeff_sub, algebraMap_coeff]
    rcases lt_or_eq_of_le (show n ≤ 0 by omega) with h | h
    · simp [h1 n h, h.ne]
    · subst h
      simp
  have h3 : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰)
      (x - algebraMap k (LaurentSeries k) (x.coeff 0)) <
      (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰) 1 := by
    rw [map_one]
    refine lt_of_le_of_lt h2 ?_
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  rw [lt_iff w hw, map_one] at h3
  exact h3

omit hF in
theorem const_le_one (c : k)
    (hw : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).IsEquiv w) :
    w (algebraMap k (LaurentSeries k) c) ≤ 1 := by
  rw [← map_one w, ← hw, map_one]
  have h1 : (1 : ℤᵐ⁰) = WithZero.exp (-(0 : ℤ)) := by simp
  rw [h1, LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
  intro n hn
  rw [algebraMap_coeff]
  simp [hn.ne]

/-- Constants in `NA w A`. -/
def κ : k →+* NA w A := (algebraMap (LaurentSeries k) (NA w A)).comp (algebraMap k (LaurentSeries k))

/-- Key step: an element of `A` of norm `≤ 1` is within distance `< 1` of a constant. -/
theorem exists_const_near [IsAlgClosed k] (a : NA w A) (ha : ‖a‖ ≤ 1) :
    ∃ c : k, ‖a - κ w A c‖ < 1 := by
  have hw := hF.out
  have hint : IsIntegral (Base w) a := Algebra.IsIntegral.isIntegral a
  set p := minpoly (Base w) a with hp_def
  have hpm : p.Monic := minpoly.monic hint
  have hcoef : ∀ n, ‖p.coeff n‖ ≤ 1 := (spectralValue_le_one_iff hpm).mp ha
  set d := p.natDegree with hd_def
  let ĉ : ℕ → k := fun n => (p.coeff n).ofAbs.coeff 0
  have hĉ : ∀ n, w ((p.coeff n).ofAbs - algebraMap k (LaurentSeries k) (ĉ n)) < 1 := fun n =>
    exists_const_sub_lt w _ (by
      have := hcoef n
      change ((w (p.coeff n).ofAbs : ℝ)) ≤ 1 at this
      exact_mod_cast this) hw
  set q : k[X] := X ^ d + ∑ i ∈ Finset.range d, C (ĉ i) * X ^ i with hq_def
  have hqdeg : (∑ i ∈ Finset.range d, C (ĉ i) * X ^ i).degree < (d : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by
      rw [Finset.mem_range] at hi; exact_mod_cast hi)
  have hqm : q.Monic := monic_X_pow_add hqdeg
  have hqc : ∀ i, q.coeff i = if i = d then 1 else if i < d then ĉ i else 0 := by
    intro i
    rw [hq_def, coeff_add, coeff_X_pow, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    by_cases h : i = d
    · subst h; simp
    · simp [h]
  set P := p.map (algebraMap (Base w) (NA w A)) with hP
  set Q := q.map (κ w A) with hQ
  have hPa : P.eval a = 0 := by rw [hP, eval_map_algebraMap]; exact minpoly.aeval _ _
  -- coefficientwise smallness of `Q - P`
  have hsmall : ∀ i ∈ Finset.range (d + 1), ‖(Q - P).coeff i * a ^ i‖ < 1 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [norm_mul, norm_pow]
    have hai : ‖a‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) ha
    have hc : ‖(Q - P).coeff i‖ < 1 := by
      rw [coeff_sub, hQ, hP, coeff_map, coeff_map, hqc]
      by_cases h : i = d
      · subst h
        rw [if_pos rfl, map_one, hpm.coeff_natDegree, map_one, sub_self, norm_zero]
        exact one_pos
      · have hlt : i < d := by omega
        rw [if_neg h, if_pos hlt]
        change ‖algebraMap (Base w) (NA w A)
            (WithAbs.toAbs (absVal w) (algebraMap k (LaurentSeries k) (ĉ i))) -
          algebraMap (Base w) (NA w A) (p.coeff i)‖ < 1
        rw [← map_sub]
        change spectralNorm (Base w) (NA w A) (algebraMap (Base w) (NA w A) _) < 1
        rw [spectralNorm_extends]
        change ((w (algebraMap k (LaurentSeries k) (ĉ i) - (p.coeff i).ofAbs) : ℝ)) < 1
        rw [Valuation.map_sub_swap]
        exact_mod_cast hĉ i
    calc ‖(Q - P).coeff i‖ * ‖a‖ ^ i ≤ ‖(Q - P).coeff i‖ * 1 :=
          mul_le_mul_of_nonneg_left hai (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hc
  have hqnat : q.natDegree = d := by
    rw [hq_def, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hQPdeg : (Q - P).natDegree < d + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
    · rw [hQ, natDegree_map, hqnat]
    · rw [hP, natDegree_map]
  have heval : (Q - P).eval a = ∑ i ∈ Finset.range (d + 1), (Q - P).coeff i * a ^ i :=
    eval_eq_sum_range' hQPdeg a
  have hQa : ‖Q.eval a‖ < 1 := by
    have : Q.eval a = (Q - P).eval a := by rw [eval_sub, hPa, sub_zero]
    rw [this, heval]
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (Finset.nonempty_range_add_one) (fun i => (Q - P).coeff i * a ^ i)
    exact lt_of_le_of_lt hle (hsmall i hi)
  have hqs : q.Splits := IsAlgClosed.splits q
  have hQs : Q.Splits := hqs.map _
  rw [hQs.eval_eq_prod_roots_of_monic (hqm.map _), hQ, hqs.roots_map, Multiset.map_map] at hQa
  simp only [Function.comp_def] at hQa
  by_contra hcon
  push Not at hcon
  have h1 : 1 ≤ (q.roots.map fun r => ‖a - κ w A r‖).prod :=
    one_le_multiset_prod _ _ (fun r _ => hcon r)
  have e : (q.roots.map fun r => ‖a - κ w A r‖).prod =
      ‖(q.roots.map fun r => a - κ w A r).prod‖ :=
    q.roots.prod_hom' (NormedField.toMulRingNorm (NA w A)) (fun r => a - κ w A r)
  linarith

/-- The constants of `ΩL w A`, as seen through `A`. -/
def constL (c : k) : ΩL w A :=
  embedL w A (algebraMap (LaurentSeries k) A (algebraMap k (LaurentSeries k) c))

theorem constL_mem (c : k) : constL w A c ∈ (valueL w A).valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff, constL, onBase]
  exact const_le_one w c hF.out

/-- The residue map on constants. -/
def residueHom : k →+* IsLocalRing.ResidueField (valueL w A).valuationSubring :=
  (IsLocalRing.residue (valueL w A).valuationSubring).comp
    ((((embedL w A).comp (algebraMap (LaurentSeries k) A)).comp
      (algebraMap k (LaurentSeries k))).codRestrict (valueL w A).valuationSubring
      (constL_mem w A))

theorem residueHom_surjective [IsAlgClosed k] : Function.Surjective (residueHom w A) := by
  intro ρ
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective ρ
  have hy : ‖(y : ΩL w A)‖ ≤ 1 := by
    have := y.2
    rw [Valuation.mem_valuationSubring_iff] at this
    rw [← valueL_apply]
    exact_mod_cast this
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp
    (UniformSpace.Completion.denseRange_coe (α := NA w A)) (y : ΩL w A) 1 one_pos
  rw [dist_eq_norm] at ha
  have ha1 : ‖a‖ ≤ 1 := by
    rw [← UniformSpace.Completion.norm_coe]
    have e : ((a : NA w A) : ΩL w A) = (y : ΩL w A) + -((y : ΩL w A) - a) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy ?_)
    rw [norm_neg]
    exact ha.le
  obtain ⟨c, hc⟩ := exists_const_near w A a ha1
  refine ⟨c, ?_⟩
  symm
  rw [← sub_eq_zero]
  change IsLocalRing.residue _ y -
    IsLocalRing.residue _ ⟨constL w A c, constL_mem w A c⟩ = 0
  rw [← map_sub, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring (valueL w A)).lt_one_iff_lt_one]
  change valueL w A ((y : ΩL w A) - constL w A c) < 1
  have hlt : ‖(y : ΩL w A) - constL w A c‖ < 1 := by
    have e : (y : ΩL w A) - constL w A c =
        ((y : ΩL w A) - a) + ((a - κ w A c : NA w A) : ΩL w A) := by
      rw [UniformSpace.Completion.coe_sub]
      change _ = _ + (_ - ((κ w A c : NA w A) : ΩL w A))
      unfold constL
      ring_nf
      rfl
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha ?_)
    rw [UniformSpace.Completion.norm_coe]
    exact hc
  have : (valueL w A ((y : ΩL w A) - constL w A c) : ℝ) < 1 := by
    rw [valueL_apply]; exact hlt
  exact_mod_cast this

/-- **(d)** The residue field of `ΩL w A` is `k`. -/
def residueEquiv [IsAlgClosed k] :
    k ≃+* IsLocalRing.ResidueField (valueL w A).valuationSubring :=
  RingEquiv.ofBijective (residueHom w A) ⟨(residueHom w A).injective, residueHom_surjective w A⟩

end Instances

/-! ### (b) uniqueness of the extension -/

/-- **(b)** The extension of `w` to an algebraic extension of `F` is unique. -/
theorem laurent_unique (L : Type) [Field L]
    [Algebra (LaurentSeries k) L] [Algebra.IsAlgebraic (LaurentSeries k) L]
    (w : Valuation (LaurentSeries k) ℝ≥0)
    (hw : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).IsEquiv w)
    (v₁ v₂ : Valuation L ℝ≥0)
    (h₁ : ∀ x, v₁ (algebraMap (LaurentSeries k) L x) = w x)
    (h₂ : ∀ x, v₂ (algebraMap (LaurentSeries k) L x) = w x) : v₁ = v₂ := by
  haveI : Fact ((Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).IsEquiv w) := ⟨hw⟩
  haveI := isAlgebraic_base w L
  have key : ∀ v : Valuation L ℝ≥0, (∀ x, v (algebraMap (LaurentSeries k) L x) = w x) →
      ∀ y, (v y : ℝ) = spectralNorm (Base w) L y := by
    intro v hv y
    exact spectralNorm_unique_field_norm_ext (K := Base w) (f := absVal v)
      (fun x => by
        change ((v (algebraMap (LaurentSeries k) L x.ofAbs)) : ℝ) = _
        rw [hv]
        rfl) y
  ext y
  exact (key v₁ h₁ y).trans (key v₂ h₂ y).symm

end LaurentComp

namespace Katz

open LaurentComp

/-- **`LaurentCompletionTheory`, proved** (no hypotheses, any characteristic). -/
theorem laurentCompletionTheory : LaurentCompletionTheory where
  completion k A _ _ _ _ _ _ w hw := by
    haveI : Fact ((Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).IsEquiv w) := ⟨hw⟩
    exact ⟨{ L := ΩL w A
             v := valueL w A
             complete := completeSpace_withAbs (Ladic.valuationRealAbsoluteValue (valueL w A))
               (fun _ => rfl)
             embed := embedL w A
             onBase := onBase w A
             residue := residueEquiv w A
             residue_onConstants := fun x => ⟨constL_mem w A x, rfl⟩
             extendsAut := extendsAut w A }⟩
  unique k L _ _ _ _ w hw v₁ v₂ h₁ h₂ := laurent_unique L w hw v₁ v₂ h₁ h₂

end Katz

#print axioms Katz.laurentCompletionTheory

#print axioms LaurentComp.completeSpace_base
#print axioms LaurentComp.extendsAut
#print axioms LaurentComp.laurent_unique
