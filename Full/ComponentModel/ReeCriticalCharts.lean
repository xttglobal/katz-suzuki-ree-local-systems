/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeOriginGlue

/-! # Ree charts: chart ring maps for a translated sheet

A *sheet* is the change of coordinate `ξ = z + ρ Z`, `Y = W + y` on the Ree
curve `Q`.  Given an integral phase `F ∈ O[Z]` whose image in `L[Z]` is
`f(z + ρ Z) − (y³ − y)` (with `f = quadraticLocalCubicPhase n s`), this file builds

* `sheetAffineMap : asAffineRing O 3 F → QuadraticLocalCurveAlgebra n s`
  (`Z ↦ (ξ − z)/ρ`, `W ↦ Y − y`);
* `sheetInfinityMap : asInfinityRing O 3 M F → B_g`, where `B = CoordinateAlgebra n s`
  is Q's infinity chart (coordinate `u = 1/ξ`, root `R = u^M Y`) and `g = 1 − z u`
  (`w ↦ ρu/g`, `V ↦ (ρ/g)^M (R − y u^M)`);
* `sheet_overlap_compat`: on anything mapping to both the overlap of `Q` and `B_g`
  compatibly over `B`, the two composites into `asModel` agree.

The critical sheets of the Ree curve are the instances with `ρ = criticalSheetRadius`;
see `ReeCriticalGeneric.lean`.
-/

noncomputable section
namespace Ree.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Katz.ComponentModel Ree.InfinityChart
open scoped TensorProduct LaurentPolynomial
set_option autoImplicit false
set_option maxHeartbeats 800000

/-! ## Two polynomial identities -/

/-- Homogenised evaluation: `P(a γ) = γ^N Σ_j P_j a^j c^{N−j}` when `γ c = 1`. -/
theorem eval₂_mul_inv_homog {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (P : R[X])
    (N : ℕ) (hP : P.natDegree ≤ N) (a γ c : S) (hγ : γ * c = 1) :
    eval₂ φ (a * γ) P = γ ^ N * ∑ j ∈ Finset.range (N + 1), φ (P.coeff j) * a ^ j * c ^ (N - j) := by
  rw [eval₂_eq_sum_range' φ (by omega : P.natDegree < N + 1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ N := by simp at hj; omega
  obtain ⟨k, rfl⟩ : ∃ k, N = j + k := ⟨N - j, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have h : (γ * c) ^ k = 1 := by rw [hγ, one_pow]
  linear_combination (-(φ (P.coeff j)) * (a * γ) ^ j) * h

variable {L Γ : Type} [Field L] [CharP L 3] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation L Γ) (n : ℕ) (s : L)

local notation "O" => v.valuationSubring
local notation "M" => scaleExponent n
local notation "f" => quadraticLocalCubicPhase n s

theorem reflect_scale_reverse (hs : s ≠ 0) : reflect (3 * M) f = X * (f).reverse := by
  have hdeg : (f).natDegree = 2 * D n := quadraticLocalCubicPhase_natDegree n s hs
  have e := scaleExponent_identity n
  ext j
  rw [coeff_reflect]
  rcases j with _ | k
  · rw [coeff_X_mul_zero, revAt_le (Nat.zero_le _), Nat.sub_zero,
      coeff_eq_zero_of_natDegree_lt (by omega : (f).natDegree < 3 * M)]
  · rw [coeff_X_mul, coeff_reverse, hdeg]
    by_cases hk : k ≤ 2 * D n
    · rw [revAt_le (by omega : k + 1 ≤ 3 * M), revAt_le hk,
        show 3 * M - (k + 1) = 2 * D n - k by omega]
    · rw [revAt_eq_self_of_lt (by omega : 3 * M < k + 1), revAt_eq_self_of_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega : (f).natDegree < k + 1),
        coeff_eq_zero_of_natDegree_lt (by omega : (f).natDegree < k)]

/-- The data of a translated sheet. -/
structure SheetData where
  z : L
  ρ : L
  y : L
  F : (v.valuationSubring)[X]
  hρ : ρ ≠ 0
  hdeg : F.natDegree ≤ 3 * scaleExponent n
  hmap : F.map v.valuationSubring.subtype =
    (quadraticLocalCubicPhase n s).comp (C z + C ρ * X) - C (y ^ 3 - y)

variable {v n s}

theorem SheetData.natDegree_map (d : SheetData v n s) :
    (d.F.map v.valuationSubring.subtype).natDegree ≤ 3 * M :=
  (natDegree_map_le).trans d.hdeg

/-- The sheet identity at a point: with `x = ρt/(1−zt)`, `(1−zt)^N P(x) = ρ^N (t^N f(1/t) − Φ t^N)`,
packaged as a polynomial identity. -/
theorem sheet_homog_identity [Infinite L] (hs : s ≠ 0) (d : SheetData v n s) :
    (∑ j ∈ Finset.range (3 * M + 1),
        C ((reflect (3 * M) (d.F.map v.valuationSubring.subtype)).coeff j) * (C d.ρ * X) ^ j *
          (1 - C d.z * X) ^ (3 * M - j)) =
      C (d.ρ ^ (3 * M)) * (X * (f).reverse - C (d.y ^ 3 - d.y) * X ^ (3 * M)) := by
  set N := 3 * M with hN
  set FL := d.F.map v.valuationSubring.subtype with hFL
  have hFdeg : FL.natDegree ≤ N := d.natDegree_map
  have hfdeg : (f).natDegree ≤ N := by
    have := quadraticLocalCubicPhase_natDegree n s hs
    have e := scaleExponent_identity n
    omega
  have hPdeg : (reflect N FL).natDegree ≤ N :=
    natDegree_reflect_le.trans (max_le le_rfl hFdeg)
  apply eq_of_infinite_eval_eq
  have hfin : ({0, d.z⁻¹} : Set L).Finite := Set.toFinite _
  refine hfin.infinite_compl.mono ?_
  intro t ht
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
  obtain ⟨ht0, htz⟩ := ht
  have hg : 1 - d.z * t ≠ 0 := by
    intro h
    apply htz
    have : d.z * t = 1 := by linear_combination -h
    exact (eq_inv_of_mul_eq_one_right this)
  simp only [Set.mem_setOf_eq, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, eval_sub,
    eval_one]
  -- left side via homogenised evaluation
  have hG := eval₂_mul_inv_homog (RingHom.id L) (reflect N FL) N hPdeg (d.ρ * t) (1 - d.z * t)⁻¹
    (1 - d.z * t) (inv_mul_cancel₀ hg)
  simp only [RingHom.id_apply] at hG
  have hsum : ∑ j ∈ Finset.range (N + 1), (reflect N FL).coeff j * (d.ρ * t) ^ j *
      (1 - d.z * t) ^ (N - j) = (1 - d.z * t) ^ N * eval₂ (RingHom.id L) (d.ρ * t * (1 - d.z * t)⁻¹)
        (reflect N FL) := by
    rw [hG, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hg, one_pow, one_mul]
  rw [hsum]
  -- `P(x) = x^N F(1/x)`
  have hρ := d.hρ
  set x := d.ρ * t * (1 - d.z * t)⁻¹ with hx
  have hx0 : x ≠ 0 := mul_ne_zero (mul_ne_zero d.hρ ht0) (inv_ne_zero hg)
  letI := invertibleOfNonzero (inv_ne_zero hx0)
  have hR1 := eval₂_reflect_mul_pow (RingHom.id L) x⁻¹ N FL hFdeg
  rw [invOf_eq_inv, inv_inv] at hR1
  have hP : eval₂ (RingHom.id L) x (reflect N FL) = x ^ N * eval₂ (RingHom.id L) x⁻¹ FL := by
    rw [← hR1, inv_pow]
    field_simp
  rw [hP, eval₂_id, hFL, d.hmap]
  simp only [eval_sub, eval_comp, eval_add, eval_mul, eval_C, eval_X]
  have hpt : d.z + d.ρ * x⁻¹ = t⁻¹ := by
    rw [hx]
    field_simp
    ring
  rw [hpt]
  -- right side: `t^N f(1/t) = reflect N f (t) = t · rev f (t)`
  letI := invertibleOfNonzero (inv_ne_zero ht0)
  have hR2 := eval₂_reflect_mul_pow (RingHom.id L) t⁻¹ N f hfdeg
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, hN, reflect_scale_reverse n s hs, ← hN] at hR2
  have hrev : eval t (X * (f).reverse) = t ^ N * eval t⁻¹ f := by
    rw [← hR2, inv_pow]
    field_simp
  simp only [eval_mul, eval_X] at hrev
  rw [hrev]
  have hxt : (1 - d.z * t) * x = d.ρ * t := by
    rw [hx]
    field_simp
  have key : (1 - d.z * t) ^ N * x ^ N = d.ρ ^ N * t ^ N := by rw [← mul_pow, hxt, mul_pow]
  linear_combination (eval t⁻¹ f - (d.y ^ 3 - d.y)) * key

/-! ## The affine chart map -/

/-- `O[Z] → L[ξ]`, `Z ↦ (ξ − z)/ρ`. -/
def sheetAffineBase (d : SheetData v n s) : O[X] →+* L[X] :=
  (Polynomial.compRingHom (C d.ρ⁻¹ * (X - C d.z))).comp
    (Polynomial.mapRingHom v.valuationSubring.subtype)

theorem sheetAffineBase_phase (d : SheetData v n s) :
    sheetAffineBase d d.F = f - C (d.y ^ 3 - d.y) := by
  change (d.F.map v.valuationSubring.subtype).comp (C d.ρ⁻¹ * (X - C d.z)) = _
  rw [d.hmap, sub_comp, comp_assoc, C_comp]
  have : (C d.z + C d.ρ * X).comp (C d.ρ⁻¹ * (X - C d.z)) = (X : L[X]) := by
    rw [add_comp, C_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ d.hρ, C_1, one_mul]
    ring
  rw [this, comp_X]

theorem three_eq_zero_of_algebra (A : Type*) [CommRing A] [Algebra L A] : (3 : A) = 0 := by
  have h3 : (3 : L) = 0 := by exact_mod_cast CharP.cast_eq_zero L 3
  rw [← map_ofNat (algebraMap L A) 3, h3, map_zero]

/-- The affine chart map `Z ↦ (ξ − z)/ρ`, `W ↦ Y − y`. -/
def sheetAffineMap (d : SheetData v n s) :
    asAffineRing O 3 d.F →+* QuadraticLocalCurveAlgebra n s :=
  AdjoinRoot.lift ((algebraMap L[X] (QuadraticLocalCurveAlgebra n s)).comp (sheetAffineBase d))
    (primeASGenerator 3 (f) - algebraMap L[X] (QuadraticLocalCurveAlgebra n s) (C d.y)) (by
      rw [primeASPolynomial_eval₂, RingHom.comp_apply, sheetAffineBase_phase]
      have hG := primeASGenerator_equation 3 (f)
      have h3 := three_eq_zero_of_algebra (L := L) (QuadraticLocalCurveAlgebra n s)
      set G := primeASGenerator 3 (f)
      set c := algebraMap L[X] (QuadraticLocalCurveAlgebra n s) (C d.y)
      have hc : algebraMap L[X] (QuadraticLocalCurveAlgebra n s) (C (d.y ^ 3 - d.y)) = c ^ 3 - c := by
        rw [C_sub, C_pow, map_sub, map_pow]
      rw [map_sub, hc]
      linear_combination hG + (-G ^ 2 * c + G * c ^ 2) * h3)

theorem sheetAffineMap_base (d : SheetData v n s) :
    (sheetAffineMap d).comp (algebraMap O[X] (asAffineRing O 3 d.F)) =
      (algebraMap L[X] (QuadraticLocalCurveAlgebra n s)).comp (sheetAffineBase d) := by
  apply RingHom.ext
  intro q
  unfold sheetAffineMap
  simp only [RingHom.comp_apply, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

theorem sheetAffineMap_generator (d : SheetData v n s) :
    sheetAffineMap d (primeASGenerator 3 d.F) =
      primeASGenerator 3 (f) - algebraMap L[X] (QuadraticLocalCurveAlgebra n s) (C d.y) := by
  unfold sheetAffineMap
  exact AdjoinRoot.lift_root _

/-! ## The infinity chart map on `D(1 − z u)` -/

/-- `g = 1 − z u` on Q's infinity chart. -/
def sheetG (d : SheetData v n s) : CoordinateAlgebra n s :=
  algebraMap L[X] (CoordinateAlgebra n s) (1 - C d.z * X)

/-- The localisation `B_g`. -/
abbrev SheetBg (d : SheetData v n s) := Localization.Away (sheetG d)

/-- `L[u] → B_g`. -/
def sheetIota (d : SheetData v n s) : L[X] →+* SheetBg d :=
  (algebraMap (CoordinateAlgebra n s) (SheetBg d)).comp (algebraMap L[X] (CoordinateAlgebra n s))

/-- `1/g ∈ B_g`. -/
def sheetGamma (d : SheetData v n s) : SheetBg d := IsLocalization.Away.invSelf (sheetG d)

theorem sheetGamma_spec (d : SheetData v n s) :
    sheetIota d (1 - C d.z * X) * sheetGamma d = 1 :=
  IsLocalization.Away.mul_invSelf (sheetG d)

/-- `O[w] → B_g`, `w ↦ ρ u / g`. -/
def sheetInfinityBase (d : SheetData v n s) : O[X] →+* SheetBg d :=
  Polynomial.eval₂RingHom ((sheetIota d).comp (C.comp v.valuationSubring.subtype))
    (sheetIota d (C d.ρ * X) * sheetGamma d)

theorem sheetInfinityBase_reflect [Infinite L] (hs : s ≠ 0) (d : SheetData v n s) :
    sheetInfinityBase d (asReflect O 3 M d.F) =
      sheetGamma d ^ (3 * M) * (sheetIota d (C d.ρ) ^ (3 * M) *
        (sheetIota d (X * (f).reverse) -
          (sheetIota d (C d.y) ^ 3 - sheetIota d (C d.y)) * sheetIota d X ^ (3 * M))) := by
  have hPdeg : (reflect (3 * M) (d.F.map v.valuationSubring.subtype)).natDegree ≤ 3 * M :=
    natDegree_reflect_le.trans (max_le le_rfl d.natDegree_map)
  change eval₂ ((sheetIota d).comp (C.comp v.valuationSubring.subtype))
    (sheetIota d (C d.ρ * X) * sheetGamma d) (reflect (3 * M) d.F) = _
  rw [show (sheetIota d).comp (C.comp v.valuationSubring.subtype) =
      ((sheetIota d).comp C).comp v.valuationSubring.subtype from rfl, ← eval₂_map, ← reflect_map,
    eval₂_mul_inv_homog _ _ (3 * M) hPdeg _ (sheetGamma d) (sheetIota d (1 - C d.z * X))
      (by rw [mul_comm]; exact sheetGamma_spec d)]
  have hsum := congrArg (sheetIota d) (sheet_homog_identity hs d)
  simp only [map_sum, map_mul, map_pow, RingHom.comp_apply] at hsum ⊢
  rw [hsum]
  simp only [map_mul, map_sub, map_pow, C_sub, C_pow]

/-- The root image `(ρ/g)^M (R − y u^M)`. -/
def sheetInfinityRoot (d : SheetData v n s) : SheetBg d :=
  (sheetIota d (C d.ρ) * sheetGamma d) ^ M *
    (algebraMap (CoordinateAlgebra n s) (SheetBg d) (AdjoinRoot.root (equation n s)) -
      sheetIota d (C d.y * X ^ M))

/-- The infinity chart map on `D(g)`. -/
def sheetInfinityMap [Infinite L] (hs : s ≠ 0) (d : SheetData v n s) :
    asInfinityRing O 3 M d.F →+* SheetBg d :=
  AdjoinRoot.lift (sheetInfinityBase d) (sheetInfinityRoot d) (by
    have hR : AdjoinRoot.root (equation n s) ^ 3 -
        algebraMap L[X] (CoordinateAlgebra n s) (X ^ (2 * M)) * AdjoinRoot.root (equation n s) =
        algebraMap L[X] (CoordinateAlgebra n s) (X * (f).reverse) :=
      cubicRoot_equation (X ^ (2 * scaleExponent n) : L[X]) (X * (f).reverse)
    have hR' := congrArg (algebraMap (CoordinateAlgebra n s) (SheetBg d)) hR
    simp only [map_sub, map_mul, map_pow] at hR'
    have h3 := three_eq_zero_of_algebra (L := L) (SheetBg d)
    simp only [asInfinityPolynomial, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    rw [sheetInfinityBase_reflect hs d]
    have hX : sheetInfinityBase d (X ^ ((3 - 1) * M)) =
        (sheetIota d (C d.ρ) * sheetIota d X * sheetGamma d) ^ (2 * M) := by
      simp only [sheetInfinityBase, coe_eval₂RingHom, eval₂_X_pow, map_mul,
        show (3 - 1) * M = 2 * M by omega]
    rw [hX, sheetInfinityRoot]
    simp only [map_mul, map_pow]
    set r := algebraMap (CoordinateAlgebra n s) (SheetBg d) (AdjoinRoot.root (equation n s))
    set U := sheetIota d X
    set Y := sheetIota d (C d.y)
    set P := sheetIota d (f).reverse
    set ρ' := sheetIota d (C d.ρ)
    set γ := sheetGamma d
    change r ^ 3 - U ^ (2 * M) * r = U * P at hR'
    linear_combination (ρ' * γ) ^ (3 * M) * hR' +
      (ρ' * γ) ^ (3 * M) * (-(r ^ 2 * Y * U ^ M) + r * Y ^ 2 * U ^ (2 * M)) * h3)

theorem sheetInfinityMap_base [Infinite L] (hs : s ≠ 0) (d : SheetData v n s) :
    (sheetInfinityMap hs d).comp (algebraMap O[X] (asInfinityRing O 3 M d.F)) =
      sheetInfinityBase d := by
  apply RingHom.ext
  intro q
  unfold sheetInfinityMap
  simp only [RingHom.comp_apply, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

theorem sheetInfinityMap_root [Infinite L] (hs : s ≠ 0) (d : SheetData v n s) :
    sheetInfinityMap hs d (AdjoinRoot.root (asInfinityPolynomial O 3 M d.F)) = sheetInfinityRoot d := by
  unfold sheetInfinityMap
  exact AdjoinRoot.lift_root _

end Ree.ComponentModel
