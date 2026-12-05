/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.Mathlib.LaurentCompletion

/-!
# Henselian valuation rings of finite extensions of `k((t))`

* `LaurentComp.henselian_of_complete` : if `v : Valuation L ℝ≥0` and `L` is complete for
  `|x| = v x`, then `v.valuationSubring` is a Henselian local ring (Newton's method; no
  discreteness needed).
* `LaurentComp.completeSpace_of_finite` : a finite extension `L` of `F = k((t))` is complete for
  any `v` extending a real valuation `w` equivalent to the `t`-adic one (`F` is complete by
  `completeSpace_base`, and `L` is a finite-dimensional normed space over it).
* `LaurentComp.finiteHenselian_laurent` and `finiteHenselian_of_laurentEquiv` : the `finiteHenselian`
  field of `CompleteValuationTheory` for bases isomorphic to `k((t))` with `w` equivalent to the
  Laurent valuation (in the same form as the `Full/Fundamental` restatement of `unique`), with the
  `[HenselianLocalRing w.valuationSubring]` instance replaced by that data.

The field as stated in the library (arbitrary `K` with Henselian `w`) is NOT covered: that needs
"finite extensions of Henselian valued fields are Henselian", which Mathlib lacks.
-/

noncomputable section

open Polynomial Filter Topology CompletedAlgClosure
open scoped NNReal LaurentSeries WithZero

namespace LaurentComp

/-- The valuation ring of a complete real-valued field is Henselian. -/
theorem henselian_of_complete {L : Type} [Field L] (v : Valuation L ℝ≥0)
    [CompleteSpace (Base v)] : HenselianLocalRing v.valuationSubring := by
  set O := v.valuationSubring with hO
  have hmax : ∀ x : O, x ∈ IsLocalRing.maximalIdeal O ↔ v (x : L) < 1 := fun x => by
    rw [ValuationSubring.valuation_lt_one_iff,
      ← (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one]
  have hunit : ∀ x : O, IsUnit x ↔ v (x : L) = 1 := fun x => by
    rw [ValuationSubring.valuation_eq_one_iff,
      ← (Valuation.isEquiv_valuation_valuationSubring v).eq_one_iff_eq_one]
  have hle : ∀ x : O, v (x : L) ≤ 1 := fun x => x.2
  refine ⟨fun f _ a₀ h₁ h₂ => ?_⟩
  set D := derivative f
  set t := v ((f.eval a₀ : O) : L) with ht_def
  have ht : t < 1 := (hmax _).mp h₁
  let P : O → Prop := fun x => v ((D.eval x : O) : L) = 1 ∧ v ((f.eval x : O) : L) ≤ t
  have step : ∀ x : O, P x → ∃ y : O, P y ∧ v ((f.eval y : O) : L) ≤ t * v ((f.eval x : O) : L) ∧
      v ((y : L) - x) = v ((f.eval x : O) : L) := by
    rintro x ⟨hD, hfx⟩
    have hu : IsUnit (D.eval x) := (hunit _).mpr hD
    set h : O := -(f.eval x) * ↑(hu.unit⁻¹) with hh
    have hvinv : v (((hu.unit⁻¹ : Oˣ) : O) : L) = 1 := (hunit _).mp (Units.isUnit _)
    have hvh : v (h : L) = v ((f.eval x : O) : L) := by
      rw [hh]
      push_cast
      rw [map_mul, Valuation.map_neg, hvinv, mul_one]
    obtain ⟨k, hk⟩ := binomExpansion f x h
    have hDh : D.eval x * h = -(f.eval x) := by
      rw [hh, mul_comm, mul_assoc, mul_comm _ (D.eval x), hu.mul_val_inv, mul_one]
    have hfy : f.eval (x + h) = k * h ^ 2 := by
      rw [hk, hDh]; ring
    obtain ⟨z, hz⟩ := evalSubFactor D (x + h) x
    have hDy : D.eval (x + h) = D.eval x + z * h := by
      rw [← sub_eq_iff_eq_add', hz]; ring
    have hvf1 : v ((f.eval x : O) : L) ≤ 1 := hfx.trans ht.le
    have hfy' : v ((f.eval (x + h) : O) : L) ≤ t * v ((f.eval x : O) : L) := by
      rw [hfy]
      push_cast
      rw [map_mul, map_pow, hvh]
      calc v (k : L) * v ((f.eval x : O) : L) ^ 2 ≤ 1 * v ((f.eval x : O) : L) ^ 2 :=
            mul_le_mul_of_nonneg_right (hle k) zero_le
        _ = v ((f.eval x : O) : L) * v ((f.eval x : O) : L) := by ring
        _ ≤ t * v ((f.eval x : O) : L) := mul_le_mul_of_nonneg_right hfx zero_le
    refine ⟨x + h, ⟨?_, ?_⟩, hfy', ?_⟩
    · rw [hDy]
      push_cast
      rw [Valuation.map_add_eq_of_lt_left, hD]
      rw [hD, map_mul]
      calc v (z : L) * v (h : L) ≤ 1 * v (h : L) := mul_le_mul_of_nonneg_right (hle z) zero_le
        _ = v ((f.eval x : O) : L) := by rw [one_mul, hvh]
        _ < 1 := lt_of_le_of_lt hfx ht
    · calc v ((f.eval (x + h) : O) : L) ≤ t * v ((f.eval x : O) : L) := hfy'
        _ ≤ 1 * t := mul_le_mul (ht.le) hfx zero_le zero_le
        _ = t := one_mul _
    · push_cast
      rw [add_sub_cancel_left, hvh]
  choose nx hnx using step
  have hP0 : P a₀ := ⟨(hunit _).mp h₂, le_rfl⟩
  let s : ℕ → {x : O // P x} := fun n =>
    Nat.rec (motive := fun _ => {x : O // P x}) ⟨a₀, hP0⟩
      (fun _ p => ⟨nx p.1 p.2, (hnx p.1 p.2).1⟩) n
  let a : ℕ → O := fun n => (s n).1
  have hs : ∀ n, a (n + 1) = nx (a n) (s n).2 := fun n => rfl
  have hfa : ∀ n, v ((f.eval (a n) : O) : L) ≤ t ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp [a, s, ht_def]
    | succ n ih =>
      rw [hs]
      refine ((hnx _ (s n).2).2.1).trans ?_
      rw [pow_succ' t (n + 1)]
      exact mul_le_mul_of_nonneg_left ih zero_le
  have hstep : ∀ n, v ((a (n + 1) : L) - a n) ≤ t ^ (n + 1) := fun n => by
    rw [hs, (hnx _ (s n).2).2.2]; exact hfa n
  -- pass to the metric space `Base v`
  let φ : O →+* Base v := (WithAbs.equiv (absVal v)).symm.toRingHom.comp O.subtype
  have hnorm : ∀ y : O, ‖φ y‖ = v (y : L) := fun _ => rfl
  have hnormL : ∀ y : Base v, ‖y‖ = v y.ofAbs := fun _ => rfl
  let b : ℕ → Base v := fun n => φ (a n)
  have hbb : ∀ n, dist (b n) (b (n + 1)) ≤ (t : ℝ) * (t : ℝ) ^ n := by
    intro n
    rw [dist_eq_norm, ← map_sub, hnorm, ← pow_succ']
    push_cast
    rw [Valuation.map_sub_swap]
    exact_mod_cast hstep n
  obtain ⟨β, hβ⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (t : ℝ) (t : ℝ) (by exact_mod_cast ht) hbb)
  have hβ1 : ‖β‖ ≤ 1 := by
    refine le_of_tendsto' ((continuous_norm.tendsto β).comp hβ) (fun n => ?_)
    show ‖φ (a n)‖ ≤ 1
    rw [hnorm]; exact_mod_cast hle (a n)
  let α : O := ⟨β.ofAbs, by
    rw [Valuation.mem_valuationSubring_iff]
    have : ((v β.ofAbs : ℝ≥0) : ℝ) ≤ 1 := hβ1
    exact_mod_cast this⟩
  have hφα : φ α = β := rfl
  refine ⟨α, ?_, ?_⟩
  · -- `f α = 0`
    set g := f.map φ
    have hg : ∀ y : O, g.eval (φ y) = φ (f.eval y) := fun y => by
      rw [eval_map, eval₂_at_apply]
    have h1 : Tendsto (fun n => g.eval (b n)) atTop (𝓝 (g.eval β)) :=
      (g.continuous.tendsto β).comp hβ
    have h2 : Tendsto (fun n => g.eval (b n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n => (t : ℝ) ^ (n + 1)) (fun n => ?_) ?_
      · show ‖g.eval (φ (a n))‖ ≤ _
        rw [hg, hnorm]; exact_mod_cast hfa n
      · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg t)
          (by exact_mod_cast ht : (t : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
        exact this
    have h3 : φ (f.eval α) = 0 := by rw [← hg, hφα]; exact tendsto_nhds_unique h1 h2
    have hinj : Function.Injective φ :=
      (WithAbs.equiv (absVal v)).symm.injective.comp Subtype.val_injective
    exact hinj (h3.trans (map_zero φ).symm)
  · -- `α - a₀ ∈ m`
    rw [hmax]
    have hb0 : ∀ n, ‖b n - b 0‖ ≤ t := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e : b (n + 1) - b 0 = (b (n + 1) - b n) + (b n - b 0) := by ring
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
        rw [← map_sub, hnorm]
        have := hstep n
        have h' : t ^ (n + 1) ≤ t := pow_le_of_le_one zero_le ht.le (by omega)
        exact_mod_cast this.trans h'
    have hlim : ‖β - b 0‖ ≤ t :=
      le_of_tendsto' ((continuous_norm.tendsto _).comp (hβ.sub_const (b 0))) hb0
    have : ((v ((α : L) - (a₀ : L)) : ℝ≥0) : ℝ) ≤ t := hlim
    have h4 : v ((α : L) - (a₀ : L)) ≤ t := by exact_mod_cast this
    exact lt_of_le_of_lt (by push_cast; exact h4) ht

/-- A finite extension of `k((t))` is complete for any extension of `w`. -/
theorem completeSpace_of_finite {k : Type} [Field k] (L : Type) [Field L]
    [Algebra (LaurentSeries k) L] [FiniteDimensional (LaurentSeries k) L]
    (w : Valuation (LaurentSeries k) ℝ≥0)
    (hw : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).IsEquiv w)
    (v : Valuation L ℝ≥0) (h : ∀ x, v (algebraMap (LaurentSeries k) L x) = w x) :
    CompleteSpace (Base v) := by
  haveI : Fact ((Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).IsEquiv w) := ⟨hw⟩
  letI : NormedSpace (Base w) (Base v) :=
    { norm_smul_le := fun b x => by
        refine le_of_eq ?_
        rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
        have e : (b • x).ofAbs = b.ofAbs • x.ofAbs := rfl
        rw [e, Algebra.smul_def]
        change ((v (algebraMap (LaurentSeries k) L b.ofAbs * x.ofAbs) : ℝ≥0) : ℝ) =
          (w b.ofAbs : ℝ) * (v x.ofAbs : ℝ)
        rw [map_mul, h]
        push_cast
        rfl }
  haveI : IsScalarTower (LaurentSeries k) (Base w) L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Module.Finite (Base w) L := Module.Finite.of_restrictScalars_finite (LaurentSeries k) _ _
  haveI : FiniteDimensional (Base w) (Base v) :=
    Module.Finite.equiv (WithAbs.linearEquiv (Base w) (absVal v)).symm
  exact FiniteDimensional.complete (Base w) (Base v)

/-- `finiteHenselian` for `K = k((t))` with `w` equivalent to the Laurent valuation. -/
theorem finiteHenselian_laurent {k : Type} [Field k] (L : Type) [Field L]
    [Algebra (LaurentSeries k) L] [FiniteDimensional (LaurentSeries k) L]
    (w : Valuation (LaurentSeries k) ℝ≥0)
    (hw : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).IsEquiv w)
    (v : Valuation L ℝ≥0) (h : ∀ x, v (algebraMap (LaurentSeries k) L x) = w x) :
    HenselianLocalRing v.valuationSubring := by
  haveI := completeSpace_of_finite L w hw v h
  exact henselian_of_complete v

/-- `finiteHenselian` for any `K ≃+* k((t))` with `w` equivalent to the transported Laurent
valuation (the `laurentHenselian`-style data replaces the Henselian instance). -/
theorem finiteHenselian_of_laurentEquiv (k K L : Type) [Field k] [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (e : K ≃+* LaurentSeries k)
    (w : Valuation K ℝ≥0) (hw : w.IsEquiv (Valued.v.comap e.toRingHom))
    (v : Valuation L ℝ≥0) (h : ∀ x, v (algebraMap K L x) = w x) :
    HenselianLocalRing v.valuationSubring := by
  letI : Algebra (LaurentSeries k) L := ((algebraMap K L).comp e.symm.toRingHom).toAlgebra
  letI : Algebra (LaurentSeries k) K := e.symm.toRingHom.toAlgebra
  haveI : IsScalarTower (LaurentSeries k) K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional (LaurentSeries k) K :=
    Module.Finite.of_surjective (Algebra.linearMap (LaurentSeries k) K)
      (fun y => ⟨e y, by
        rw [Algebra.linearMap_apply, RingHom.algebraMap_toAlgebra]
        exact e.symm_apply_apply y⟩)
  haveI : FiniteDimensional (LaurentSeries k) L := Module.Finite.trans K L
  let w' : Valuation (LaurentSeries k) ℝ≥0 := w.comap e.symm.toRingHom
  have hw' : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).IsEquiv w' := by
    intro x y
    have := hw (e.symm x) (e.symm y)
    simp only [Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply] at this
    exact this.symm
  exact finiteHenselian_laurent L w' hw' v (fun x => h (e.symm x))

end LaurentComp

#print axioms LaurentComp.henselian_of_complete
#print axioms LaurentComp.finiteHenselian_laurent
#print axioms LaurentComp.finiteHenselian_of_laurentEquiv
