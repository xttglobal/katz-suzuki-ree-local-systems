/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.UniformSpace.Equiv
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Henselian property and uniqueness of extensions for Laurent-series fields (Mathlib only)

Let `K` be a field with a ring isomorphism `e : K ≃+* k((X))` and `w : Valuation K ℝ≥0` equivalent
to the pull-back of the `X`-adic valuation. We prove:

* `laurent_valuationSubring_henselian`: the valuation ring of `w` is a Henselian local ring
  (it is isomorphic to `k⟦X⟧`, which is `X`-adically complete, and
  `IsAdicComplete.henselianRing` applies);
* `laurent_completeSpace`: `K` is complete for the real absolute value `x ↦ w x`
  (its uniform structure agrees with the `X`-adic one through `e`, and `k((X))` is complete);
* `valuation_extension_unique_of_complete`: over a complete nontrivially valued field, two
  real valuations of an algebraic extension that both restrict to `w` coincide (both equal the
  spectral norm, `spectralNorm_unique_field_norm_ext`);
* `laurent_valuation_extension_unique`: the combination for Laurent-type `K`.

This file imports only Mathlib.
-/

noncomputable section
namespace Katz.FullFundamental
open Polynomial IsLocalRing Filter Topology Uniformity
open scoped LaurentSeries NNReal WithZero

section Henselian

/-- Henselian local rings are stable under ring isomorphisms. -/
theorem henselianLocalRing_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [HenselianLocalRing A] (e : A ≃+* B) : HenselianLocalRing B := by
  haveI : Nontrivial B := e.injective.nontrivial
  haveI : IsLocalRing B := IsLocalRing.of_surjective' (e : A →+* B) e.surjective
  refine { toIsLocalRing := this, is_henselian := ?_ }
  intro f hf b₀ h₁ h₂
  set g : A[X] := f.map (e.symm : B →+* A) with hg_def
  have hg : g.Monic := hf.map _
  have hfg : f = g.map (e : A →+* B) := by
    rw [hg_def, Polynomial.map_map]
    conv_lhs => rw [← Polynomial.map_id (p := f)]
    congr 1
    ext x
    simp
  have heval (a : A) : f.eval (e a) = e (g.eval a) := by
    conv_lhs => rw [hfg]
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_hom (e : A →+* B) a
  have hb : g.eval (e.symm b₀) = e.symm (f.eval b₀) := by
    rw [hg_def, Polynomial.eval_map]
    exact Polynomial.eval₂_hom (e.symm : B →+* A) b₀
  have hd : g.derivative.eval (e.symm b₀) = e.symm (f.derivative.eval b₀) := by
    rw [hg_def, Polynomial.derivative_map, Polynomial.eval_map]
    exact Polynomial.eval₂_hom (e.symm : B →+* A) b₀
  rw [mem_maximalIdeal, mem_nonunits_iff] at h₁
  obtain ⟨a, ha, ha'⟩ := HenselianLocalRing.is_henselian g hg (e.symm b₀)
    (by rw [hb, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]; exact h₁)
    (by rw [hd]; exact h₂.map _)
  refine ⟨e a, ?_, ?_⟩
  · rw [IsRoot.def, heval, ha.eq_zero, map_zero]
  · have hsub : e a - b₀ = e (a - e.symm b₀) := by simp
    rw [mem_maximalIdeal, mem_nonunits_iff] at ha' ⊢
    rwa [hsub, isUnit_map_iff]

/-- `k⟦X⟧` is a Henselian local ring: it is `X`-adically complete and `(X)` is its maximal
ideal. -/
theorem henselianLocalRing_powerSeries (k : Type*) [Field k] :
    HenselianLocalRing (PowerSeries k) := by
  refine { toIsLocalRing := inferInstance, is_henselian := ?_ }
  intro f hf a₀ h₁ h₂
  rw [PowerSeries.maximalIdeal_eq_span_X] at h₁ ⊢
  exact HenselianRing.is_henselian f hf a₀ h₁ (h₂.map _)

end Henselian

section Laurent
variable {k K : Type*} [Field k] [Field K] (e : K ≃+* LaurentSeries k) (w : Valuation K ℝ≥0)
  (hw : w.IsEquiv (Valued.v.comap e.toRingHom))

include hw in
theorem mem_valuationSubring_iff_laurent (x : K) :
    x ∈ w.valuationSubring ↔ Valued.v (e x) ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff]
  have h := hw x 1
  rw [map_one, map_one] at h
  exact h

/-- The power series ring maps isomorphically onto the valuation ring of `w`. -/
def powerSeriesToValuationSubring : PowerSeries k →+* w.valuationSubring :=
  ((e.symm : LaurentSeries k →+* K).comp (HahnSeries.ofPowerSeries ℤ k)).codRestrict
    w.valuationSubring (fun F => by
      rw [mem_valuationSubring_iff_laurent e w hw]
      simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
        RingEquiv.apply_symm_apply]
      exact (LaurentSeries.val_le_one_iff_eq_coe k _).mpr ⟨F, rfl⟩)

theorem powerSeriesToValuationSubring_bijective :
    Function.Bijective (powerSeriesToValuationSubring e w hw) := by
  constructor
  · intro F G h
    have h1 := congrArg Subtype.val h
    exact HahnSeries.ofPowerSeries_injective (e.symm.injective h1)
  · rintro ⟨x, hx⟩
    rw [mem_valuationSubring_iff_laurent e w hw] at hx
    obtain ⟨F, hF⟩ := (LaurentSeries.val_le_one_iff_eq_coe k _).mp hx
    refine ⟨F, Subtype.ext ?_⟩
    change e.symm (HahnSeries.ofPowerSeries ℤ k F) = x
    rw [show (HahnSeries.ofPowerSeries ℤ k F) = e x from hF, RingEquiv.symm_apply_apply]

include hw in
/-- **`laurentHenselian`.** The valuation ring of a valuation equivalent to the Laurent valuation
is a Henselian local ring. -/
theorem laurent_valuationSubring_henselian : HenselianLocalRing w.valuationSubring :=
  haveI := henselianLocalRing_powerSeries k
  henselianLocalRing_of_ringEquiv
    (RingEquiv.ofBijective (powerSeriesToValuationSubring e w hw)
      (powerSeriesToValuationSubring_bijective e w hw))

/-- The uniformizer `e⁻¹ X`. -/
def laurentUniformizer : K := e.symm (HahnSeries.single 1 1)

theorem laurentUniformizer_value :
    Valued.v (e (laurentUniformizer e)) = WithZero.exp (-1 : ℤ) := by
  rw [laurentUniformizer, RingEquiv.apply_symm_apply]
  simpa using LaurentSeries.valuation_single_zpow k (1 : ℤ)

theorem laurentUniformizer_ne_zero : laurentUniformizer e ≠ 0 := by
  intro h
  have := laurentUniformizer_value e
  rw [h, map_zero, map_zero] at this
  exact WithZero.exp_ne_zero this.symm

include hw in
theorem laurent_value_lt_pow (n : ℕ) (z : K) :
    w z < w (laurentUniformizer e) ^ n ↔
      Valued.v (e z) < Valued.v (e (laurentUniformizer e)) ^ n := by
  rw [← map_pow, ← map_pow, ← map_pow]
  exact hw.lt_iff_lt

include hw in
theorem laurentUniformizer_lt_one : w (laurentUniformizer e) < 1 := by
  have h := laurent_value_lt_pow e w hw 1 (laurentUniformizer e)
  rw [pow_one, pow_one] at h
  have h1 : w (laurentUniformizer e) < w 1 ↔
      Valued.v (e (laurentUniformizer e)) < Valued.v (e 1) := hw.lt_iff_lt
  rw [map_one, map_one, map_one, laurentUniformizer_value] at h1
  exact h1.mpr (by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num)

theorem laurentUniformizer_pos : 0 < w (laurentUniformizer e) := by
  rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]
  exact laurentUniformizer_ne_zero e

variable (a : AbsoluteValue K ℝ) (ha : ∀ x, a x = w x)

include ha in
theorem withAbs_dist_eq (x y : WithAbs a) : dist x y = (w (x.ofAbs - y.ofAbs) : ℝ) := by
  rw [dist_eq_norm, WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_sub, ha]

include hw ha in
theorem laurent_toLaurent_uniformContinuous :
    UniformContinuous (fun x : WithAbs a => e x.ofAbs) := by
  rw [Metric.uniformity_basis_dist.uniformContinuous_iff
    (Valued.hasBasis_uniformity (LaurentSeries k) ℤᵐ⁰)]
  intro γ _
  have hγ : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by
    intro h0
    have h1 := congrArg MonoidWithZeroHom.ValueGroup₀.embedding (Units.mul_inv γ)
    rw [map_mul, h0, zero_mul, map_one] at h1
    exact zero_ne_one h1
  obtain ⟨n, hn⟩ := Valued.exists_pow_lt_of_le_exp_neg_one
    (R := LaurentSeries k) (x := e (laurentUniformizer e))
    (laurentUniformizer_value e).le (Units.mk0 _ hγ)
  refine ⟨(w (laurentUniformizer e) : ℝ) ^ n,
    pow_pos (NNReal.coe_pos.mpr (laurentUniformizer_pos e w)) n, fun x y hxy => ?_⟩
  simp only [Set.mem_setOf_eq] at hxy ⊢
  rw [withAbs_dist_eq w a ha] at hxy
  have h1 : w (x.ofAbs - y.ofAbs) < w (laurentUniformizer e) ^ n := by exact_mod_cast hxy
  rw [laurent_value_lt_pow e w hw] at h1
  rw [Valuation.restrict_lt_iff_lt_embedding, ← map_sub, ← neg_sub, map_neg, Valuation.map_neg]
  exact h1.trans hn

include hw ha in
theorem laurent_fromLaurent_uniformContinuous :
    UniformContinuous (fun x : LaurentSeries k => WithAbs.toAbs a (e.symm x)) := by
  rw [(Valued.hasBasis_uniformity (LaurentSeries k) ℤᵐ⁰).uniformContinuous_iff
    Metric.uniformity_basis_dist]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε
    (show (w (laurentUniformizer e) : ℝ) < 1 by exact_mod_cast laurentUniformizer_lt_one e w hw)
  have h0 : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).restrict
      (e (laurentUniformizer e) ^ n) ≠ 0 := by
    rw [Ne, Valuation.restrict_eq_zero_iff, map_pow]
    exact pow_ne_zero _ (by rw [laurentUniformizer_value]; exact WithZero.exp_ne_zero)
  refine ⟨Units.mk0 _ h0, trivial, fun x y hxy => ?_⟩
  simp only [Set.mem_setOf_eq, Units.val_mk0] at hxy ⊢
  rw [Valuation.restrict_lt_iff, map_pow] at hxy
  rw [withAbs_dist_eq w a ha, WithAbs.ofAbs_toAbs, WithAbs.ofAbs_toAbs, ← map_sub]
  have h1 : Valued.v (e (e.symm (x - y))) < Valued.v (e (laurentUniformizer e)) ^ n := by
    rw [RingEquiv.apply_symm_apply, ← Valuation.map_neg, neg_sub]
    exact hxy
  rw [← laurent_value_lt_pow e w hw] at h1
  calc (w (e.symm (x - y)) : ℝ) < (w (laurentUniformizer e) : ℝ) ^ n := by exact_mod_cast h1
    _ < ε := hn

/-- The identity of `K` is a uniform equivalence between the `w`-metric and the Laurent
topology. -/
def laurentUniformEquiv : WithAbs a ≃ᵤ LaurentSeries k where
  toEquiv := (WithAbs.equiv a).toEquiv.trans e.toEquiv
  uniformContinuous_toFun := laurent_toLaurent_uniformContinuous e w hw a ha
  uniformContinuous_invFun := laurent_fromLaurent_uniformContinuous e w hw a ha

include hw ha in
/-- `K` is complete for the real absolute value `x ↦ w x`. -/
theorem laurent_completeSpace : CompleteSpace (WithAbs a) :=
  (laurentUniformEquiv e w hw a ha).completeSpace_iff.mpr inferInstance

include hw in
theorem laurent_exists_one_lt : ∃ x : K, 1 < w x := by
  refine ⟨(laurentUniformizer e)⁻¹, ?_⟩
  rw [map_inv₀]
  exact one_lt_inv_iff₀.mpr ⟨laurentUniformizer_pos e w, laurentUniformizer_lt_one e w hw⟩

end Laurent

section Unique

/-- The real absolute value `x ↦ v x` of a real valuation. -/
def valuationAbs {L : Type*} [Field L] (v : Valuation L ℝ≥0) : AbsoluteValue L ℝ where
  toFun x := (v x : ℝ)
  map_mul' x y := by simp only [map_mul, NNReal.coe_mul]
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by rw [NNReal.coe_eq_zero]; exact Valuation.zero_iff v
  add_le' x y := by
    have h : (v (x + y) : ℝ) ≤ max (v x : ℝ) (v y : ℝ) := by exact_mod_cast v.map_add x y
    exact h.trans (max_le (le_add_of_nonneg_right (NNReal.coe_nonneg _))
      (le_add_of_nonneg_left (NNReal.coe_nonneg _)))

/-- **Uniqueness over a complete field.** Two real valuations of an algebraic extension that both
restrict to a nontrivial `w`, for which the base is complete, are equal. -/
theorem valuation_extension_unique_of_complete {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (w : Valuation K ℝ≥0) (a : AbsoluteValue K ℝ)
    (ha : ∀ x, a x = w x) [CompleteSpace (WithAbs a)] (hnt : ∃ x, 1 < w x)
    (v₁ v₂ : Valuation L ℝ≥0) (h₁ : ∀ x, v₁ (algebraMap K L x) = w x)
    (h₂ : ∀ x, v₂ (algebraMap K L x) = w x) : v₁ = v₂ := by
  obtain ⟨x₀, hx₀⟩ := hnt
  letI : NontriviallyNormedField (WithAbs a) :=
    { (inferInstance : NormedField (WithAbs a)) with
      non_trivial := ⟨WithAbs.toAbs a x₀, by
        rw [WithAbs.norm_toAbs_eq, ha]; exact_mod_cast hx₀⟩ }
  haveI : IsUltrametricDist (WithAbs a) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (fun x y => by
      simp only [WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_add, ha]
      exact_mod_cast w.map_add _ _)
  haveI : Algebra.IsAlgebraic (WithAbs a) L :=
    ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).of_ringHom_of_comp_eq
      (WithAbs.equiv a).toRingHom (RingHom.id L) (WithAbs.equiv a).surjective
      Function.injective_id (by ext; rfl)⟩
  have hext (v : Valuation L ℝ≥0) (hv : ∀ x, v (algebraMap K L x) = w x) (y : L) :
      (v y : ℝ) = spectralNorm (WithAbs a) L y := by
    refine spectralNorm_unique_field_norm_ext (f := valuationAbs v) (fun x => ?_) y
    change (v (algebraMap K L x.ofAbs) : ℝ) = ‖x‖
    rw [hv, WithAbs.norm_eq_apply_ofAbs, ha]
  refine Valuation.ext (fun y => ?_)
  exact NNReal.coe_injective ((hext v₁ h₁ y).trans (hext v₂ h₂ y).symm)

/-- **Uniqueness for Laurent-type fields.** -/
theorem laurent_valuation_extension_unique {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] (e : K ≃+* LaurentSeries k) (w : Valuation K ℝ≥0)
    (hw : w.IsEquiv (Valued.v.comap e.toRingHom)) (v₁ v₂ : Valuation L ℝ≥0)
    (h₁ : ∀ x, v₁ (algebraMap K L x) = w x) (h₂ : ∀ x, v₂ (algebraMap K L x) = w x) :
    v₁ = v₂ := by
  haveI := laurent_completeSpace e w hw (valuationAbs w) (fun _ => rfl)
  exact valuation_extension_unique_of_complete w (valuationAbs w) (fun _ => rfl)
    (laurent_exists_one_lt e w hw) v₁ v₂ h₁ h₂

end Unique

end Katz.FullFundamental
