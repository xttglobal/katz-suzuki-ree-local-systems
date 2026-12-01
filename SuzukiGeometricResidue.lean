/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ValuationPolynomialUnitGaussCompletion
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Valuation.Extension

/-! Residue fields of valued extensions in which algebraic elements are dense.
The result applies to a completed algebraic closure without assuming that the
complete extension itself is algebraic. -/
noncomputable section
namespace Suzuki

open Polynomial IsLocalRing Ladic

section ValuedExtension

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    (v : Valuation K NNReal) (w : Valuation L NNReal) [v.HasExtension w]

local notation "O" => v.valuationSubring
local notation "P" => w.valuationSubring

/-- Normalize an algebraic relation by a largest coefficient before reducing.
This retains a nonzero relation even if the monic relation has poles. -/
theorem residue_isAlgebraic (x : P) (hx : IsAlgebraic K (x : L)) :
    IsAlgebraic (ResidueField O) (residue P x) := by
  obtain ⟨f, hf, hfx⟩ := hx
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image f.support
    (fun j => v (f.coeff j)) (Polynomial.support_nonempty.mpr hf)
  let a := f.coeff i
  have ha : a ≠ 0 := Polynomial.mem_support_iff.mp hi
  have hc (j : ℕ) : v (f.coeff j) ≤ v a := by
    by_cases hj : j ∈ f.support
    · exact hmax j hj
    · rw [Polynomial.notMem_support_iff.mp hj, map_zero]
      exact zero_le
  let f₁ := C a⁻¹ * f
  have h₁ (j : ℕ) : v (f₁.coeff j) ≤ 1 := by
    rw [show f₁.coeff j = a⁻¹ * f.coeff j from coeff_C_mul f,
      map_mul, map_inv₀]
    calc
      (v a)⁻¹ * v (f.coeff j) ≤ (v a)⁻¹ * v a :=
        mul_le_mul_of_nonneg_left (hc j) zero_le
      _ = 1 := inv_mul_cancel₀ ((v.ne_zero_iff).mpr ha)
  obtain ⟨g, hg⟩ : ∃ g : O[X], g.map (v.valuationSubring).subtype = f₁ := by
    apply (lifts_iff_set_range f₁).mp
    rw [lifts_iff_coeff_lifts]
    exact fun j => ⟨⟨f₁.coeff j, h₁ j⟩, rfl⟩
  have hgi : g.coeff i = 1 := by
    apply Subtype.ext
    have h := congrArg (fun p : K[X] => p.coeff i) hg
    rw [Polynomial.coeff_map] at h
    change (v.valuationSubring).subtype (g.coeff i) = 1
    rw [h]
    exact (coeff_C_mul f).trans (inv_mul_cancel₀ ha)
  have hzero : g.eval₂ (algebraMap O P) x = 0 := by
    apply Subtype.ext
    change (w.valuationSubring).subtype (g.eval₂ (algebraMap O P) x) = 0
    rw [Polynomial.hom_eval₂, show (w.valuationSubring).subtype.comp (algebraMap O P) =
      (algebraMap K L).comp (v.valuationSubring).subtype from rfl, ← Polynomial.eval₂_map, hg]
    change (C a⁻¹ * f).eval₂ (algebraMap K L) (x : L) = 0
    simp only [Polynomial.eval₂_mul, ← Polynomial.aeval_def, hfx, mul_zero]
  refine ⟨g.map (residue O), ?_, ?_⟩
  · intro he
    have h := congrArg (fun p : (ResidueField O)[X] => p.coeff i) he
    rw [Polynomial.coeff_map, hgi, map_one, Polynomial.coeff_zero] at h
    exact one_ne_zero h
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rw [show (algebraMap (ResidueField O) (ResidueField P)).comp (residue O) =
      (residue P).comp (algebraMap O P) from rfl, ← Polynomial.hom_eval₂, hzero, map_zero]

/-- Reduction is unaffected by completion: a bounded point can be
approximated by a bounded algebraic point to within the strict unit ball. -/
theorem residueExtension_isAlgebraic
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) | IsAlgebraic K x.ofAbs}) :
    Algebra.IsAlgebraic (ResidueField O) (ResidueField P) where
  isAlgebraic z := by
    obtain ⟨x, rfl⟩ := residue_surjective z
    obtain ⟨y, hy, hdist⟩ := (Metric.mem_closure_iff.mp (dense
      (WithAbs.toAbs (valuationRealAbsoluteValue w) (x : L)))) 1 zero_lt_one
    have hlt : w ((x : L) - y.ofAbs) < 1 := by
      have he : dist (WithAbs.toAbs (valuationRealAbsoluteValue w) (x : L)) y =
          (w ((x : L) - y.ofAbs) : ℝ) := by rw [dist_eq_norm] <;> rfl
      rw [he] at hdist
      exact_mod_cast hdist
    have hyint : y.ofAbs ∈ P := by
      have hs := w.map_sub (x : L) ((x : L) - y.ofAbs)
      rw [sub_sub_cancel] at hs
      exact hs.trans (max_le x.property hlt.le)
    let y₀ : P := ⟨y.ofAbs, hyint⟩
    have hres : residue P x = residue P y₀ := by
      apply sub_eq_zero.mp
      rw [← map_sub, residue_eq_zero_iff, (w.valuationSubring).valuation_lt_one_iff]
      have hh : w ((x : L) - y.ofAbs) < w 1 := by rwa [map_one]
      have h := (Valuation.isEquiv_iff_val_lt_val.mp
        (w.isEquiv_valuation_valuationSubring)).mp hh
      change w.valuationSubring.valuation ((x : L) - y.ofAbs) < 1
      simpa only [map_one] using h
    rw [hres]
    exact residue_isAlgebraic v w y₀ hy

/-- The completed algebraic extension has the same residue field when
the original residue field is algebraically closed. The equivalence is the
original residue map on every integral coefficient. -/
def residueEquivOfDenseAlgebraic [IsAlgClosed (ResidueField O)]
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) | IsAlgebraic K x.ofAbs}) :
    ResidueField O ≃+* ResidueField P := by
  letI : Algebra.IsAlgebraic (ResidueField O) (ResidueField P) :=
    residueExtension_isAlgebraic v w dense
  exact RingEquiv.ofBijective _ IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem residueEquivOfDenseAlgebraic_residue [IsAlgClosed (ResidueField O)]
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) | IsAlgebraic K x.ofAbs})
    (x : O) :
    residueEquivOfDenseAlgebraic v w dense (residue O x) = residue P (algebraMap O P x) :=
  Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap v w x

end ValuedExtension

/-- An algebraic subfield with dense image gives precisely the density
hypothesis used for residue reduction on its completion. -/
theorem denseAlgebraic_of_denseRange
    {K L₀ L : Type} [Field K] [Field L₀] [Field L] [Algebra K L₀] [Algebra K L]
    [Algebra.IsAlgebraic K L₀] (w : Valuation L NNReal) (j : L₀ →ₐ[K] L)
    (dense : DenseRange (fun x => WithAbs.toAbs (valuationRealAbsoluteValue w) (j x))) :
    Dense {x : WithAbs (valuationRealAbsoluteValue w) | IsAlgebraic K x.ofAbs} := by
  refine Dense.mono ?_ dense
  rintro _ ⟨x, rfl⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := K) x).algHom j

end Suzuki
