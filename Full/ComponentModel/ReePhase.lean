/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.QuadraticChartPhaseNormalization
import Ree.OriginalLaurentZeroQuadraticASChart
import Ree.QuadraticPhasePolynomial
import Ree.PhaseDerivativeDegreeBound
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Ree charts: the integral Artin–Schreier phases of the component models

For every Ree residue component the component model is the finite
Artin–Schreier compactification over `P¹_O` of `W³ − W = F(Z)`, where `Z` is
the disc coordinate in the coordinate `ξ` of `Q = InfinityChart.gluedCurve`
(the curve `Y³ − Y = quadraticLocalCubicPhase n s (ξ)`).

* Critical sheet, centre `z` with `z² = s c`, radius `ρ = −z b / c`
  (char 3: `ρ = z b / (2 c)`): `ξ = z + ρ Z` and
  `quadraticLocalCubicPhase (z + ρ Z) − Φ(c) = quadraticChartPhase(Z + (b/c) Z²)`
  (`criticalModelPhase_spec`), so `W = Y − y` with `y³ − y = Φ(c)`.
* Origin, `ξ = σ Z` with `σ = zeroQuadraticChartXScale n s`:
  `quadraticLocalCubicPhase (σ Z) = zeroQuadraticChartPhase n s (Z)`
  (`originModelPhase_spec`), `W = Y`.

Both phases have integral coefficients with reduction `Z²`
(`criticalModelPhaseO`, `originModelPhaseO` and their `_map`, `_reduce`).
Pure algebra; no hypotheses beyond the library's coefficient bounds.
-/

noncomputable section
namespace Ree.ComponentModel
open Polynomial
set_option autoImplicit false

section Algebra
variable {K : Type} [Field K] [CharP K 3]

/-- The coordinate change from the `ξ`-disc coordinate to the `X`-disc coordinate
on a critical sheet: `Z_X = Z + (b/c) Z²`. -/
def criticalSheetSubst (c b : K) : K[X] := X + C (b / c) * X ^ 2

/-- The critical model phase, `quadraticChartPhase` in the sheet coordinate. -/
def criticalModelPhase (n : ℕ) (s c b : K) : K[X] :=
  (quadraticChartPhase n s c b).comp (criticalSheetSubst c b)

/-- The radius of the critical sheet in `ξ`. -/
def criticalSheetRadius (c b z : K) : K := -(z * b / c)

theorem criticalSheet_square (s c b z : K) (hs : s ≠ 0) (hc : c ≠ 0) (hz : z ^ 2 = s * c) :
    (C s⁻¹ * X ^ 2).comp (C z + C (criticalSheetRadius c b z) * X) =
      (C c + C b * X).comp (criticalSheetSubst c b) := by
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have e1 : s⁻¹ * z ^ 2 = c := by rw [hz]; field_simp
  have e2 : s⁻¹ * (2 * z * criticalSheetRadius c b z) = b := by
    unfold criticalSheetRadius
    have : s⁻¹ * (2 * z * -(z * b / c)) = -2 * b * (s⁻¹ * z ^ 2) / c := by ring
    rw [this, e1]
    field_simp
    linear_combination (-b) * h3
  have e3 : s⁻¹ * criticalSheetRadius c b z ^ 2 = b * (b / c) := by
    unfold criticalSheetRadius
    have : s⁻¹ * (-(z * b / c)) ^ 2 = (s⁻¹ * z ^ 2) * b ^ 2 / c ^ 2 := by ring
    rw [this, e1]
    field_simp
  simp only [criticalSheetSubst, mul_comp, C_comp, pow_comp, X_comp, add_comp]
  calc C s⁻¹ * (C z + C (criticalSheetRadius c b z) * X) ^ 2
      = C (s⁻¹ * z ^ 2) + C (s⁻¹ * (2 * z * criticalSheetRadius c b z)) * X +
          C (s⁻¹ * criticalSheetRadius c b z ^ 2) * X ^ 2 := by
        simp only [map_mul, map_pow, map_ofNat]; ring
    _ = C c + C b * (X + C (b / c) * X ^ 2) := by
        rw [e1, e2, e3, map_mul]; ring

/-- The phase identity on a critical sheet:
`quadraticLocalCubicPhase (z + ρ Z) − Φ(c) = criticalModelPhase` for `z² = s c`. -/
theorem criticalModelPhase_spec (n : ℕ) (s c b z : K) (hs : s ≠ 0) (hc : c ≠ 0)
    (hz : z ^ 2 = s * c) :
    (quadraticLocalCubicPhase n s).comp (C z + C (criticalSheetRadius c b z) * X) -
      C ((descentPhase n s).eval c) = criticalModelPhase n s c b := by
  rw [← descentPhase_quadratic, comp_assoc, criticalSheet_square s c b z hs hc hz,
    criticalModelPhase, quadraticChartPhase, sub_comp, C_comp, comp_assoc]

/-- The phase identity at the origin. -/
theorem originModelPhase_spec (n : ℕ) (s : K) (hs : s ≠ 0) :
    (quadraticLocalCubicPhase n s).comp (C (zeroQuadraticChartXScale n s) * X) =
      zeroQuadraticChartPhase n s := by
  rw [← descentPhase_quadratic, comp_assoc, zeroQuadraticChartPhase]
  congr 1
  rw [mul_comp, C_comp, pow_comp, X_comp, zeroQuadraticChartKummer_coordinate n s hs,
    zeroQuadraticChartW, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs, C_1, one_mul]

theorem criticalModelPhase_natDegree_le (n : ℕ) (s c b : K) :
    (criticalModelPhase n s c b).natDegree ≤ 2 * D n := by
  unfold criticalModelPhase
  refine natDegree_comp_le.trans ?_
  have h1 : (quadraticChartPhase n s c b).natDegree ≤ D n := by
    unfold quadraticChartPhase
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine natDegree_comp_le.trans ?_
    have hl : (C c + C b * X : K[X]).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans (by simp)
    calc (descentPhase n s).natDegree * (C c + C b * X : K[X]).natDegree
        ≤ D n * 1 := Nat.mul_le_mul (descentPhase_natDegree_le n s) hl
      _ = D n := mul_one _
  have h2 : (criticalSheetSubst c b).natDegree ≤ 2 := by
    unfold criticalSheetSubst
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  calc (quadraticChartPhase n s c b).natDegree * (criticalSheetSubst c b).natDegree
      ≤ D n * 2 := Nat.mul_le_mul h1 h2
    _ = 2 * D n := mul_comm _ _

theorem originModelPhase_natDegree_le (n : ℕ) (s : K) :
    (zeroQuadraticChartPhase n s).natDegree ≤ 2 * D n := by
  unfold zeroQuadraticChartPhase zeroQuadraticChartW
  refine natDegree_comp_le.trans ?_
  have h2 : (C ((s ^ a n)⁻¹) * X ^ 2 : K[X]).natDegree ≤ 2 :=
    (natDegree_C_mul_le _ _).trans (by simp)
  calc (descentPhase n s).natDegree * (C ((s ^ a n)⁻¹) * X ^ 2 : K[X]).natDegree
      ≤ D n * 2 := Nat.mul_le_mul (descentPhase_natDegree_le n s) h2
    _ = 2 * D n := mul_comm _ _

end Algebra

section Integral
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

local notation "O" => v.valuationSubring

theorem mem_maximalIdeal_iff (x : O) :
    x ∈ IsLocalRing.maximalIdeal O ↔ v (x : K) < 1 := by
  rw [ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one]

/-- The integral lift of a polynomial whose coefficients are all in the valuation ring. -/
def integralLift (p : K[X]) (hp : ∀ i, v (p.coeff i) ≤ 1) : O[X] :=
  ∑ i ∈ p.support, C (⟨p.coeff i, hp i⟩ : O) * X ^ i

theorem integralLift_map (p : K[X]) (hp : ∀ i, v (p.coeff i) ≤ 1) :
    (integralLift v p hp).map v.valuationSubring.subtype = p := by
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
  simp [integralLift, Polynomial.map_sum]

theorem integralLift_reduce (p : K[X]) (hp : ∀ i, v (p.coeff i) < 1) :
    (integralLift v p (fun i => (hp i).le)).map (IsLocalRing.residue O) = 0 := by
  simp only [integralLift, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(IsLocalRing.residue_eq_zero_iff _).mpr ((mem_maximalIdeal_iff v _).mpr (hp i)),
    C_0, zero_mul]

/-- `X² +` the integral lift of a strictly small error. -/
def squarePlusSmall (p : K[X]) (hp : ∀ i, v ((p - X ^ 2).coeff i) < 1) : O[X] :=
  X ^ 2 + integralLift v (p - X ^ 2) (fun i => (hp i).le)

theorem squarePlusSmall_map (p : K[X]) (hp : ∀ i, v ((p - X ^ 2).coeff i) < 1) :
    (squarePlusSmall v p hp).map v.valuationSubring.subtype = p := by
  rw [squarePlusSmall, Polynomial.map_add, integralLift_map, Polynomial.map_pow,
    Polynomial.map_X, add_sub_cancel]

theorem squarePlusSmall_reduce (p : K[X]) (hp : ∀ i, v ((p - X ^ 2).coeff i) < 1) :
    (squarePlusSmall v p hp).map (IsLocalRing.residue O) = X ^ 2 := by
  rw [squarePlusSmall, Polynomial.map_add, integralLift_reduce v (p - X ^ 2) hp, Polynomial.map_pow,
    Polynomial.map_X, add_zero]

theorem squarePlusSmall_natDegree (p : K[X]) (hp : ∀ i, v ((p - X ^ 2).coeff i) < 1) :
    (squarePlusSmall v p hp).natDegree = p.natDegree := by
  rw [← natDegree_map_eq_of_injective (f := v.valuationSubring.subtype) Subtype.val_injective (squarePlusSmall v p hp)]
  exact congrArg natDegree (squarePlusSmall_map v p hp)

end Integral

section Ree
variable {K Γ : Type} [Field K] [CharP K 3] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ)

local notation "O" => v.valuationSubring

/-- The integral sheet substitution `Z + ε Z²`, `ε = b/c` (small). -/
def criticalSheetSubstO (c b : K) (hε : v (b / c) ≤ 1) : O[X] :=
  X + C (⟨b / c, hε⟩ : O) * X ^ 2

/-- The integral critical phase `F_k ∈ O[Z]`. -/
def criticalModelPhaseO [Infinite K] {n : ℕ} (hn : 1 ≤ n) (s c b : K) (hs : 1 < v s) (hc : v c = 1)
    (hb : v b ^ 2 = 1 / v s ^ (3 * h n + 2))
    (hcrit : (descentPhase n s).derivative.eval c = 0)
    (hquad : s ^ (3 * h n + 2) * c ^ (m n - 2) * b ^ 2 = -1) (hε : v (b / c) ≤ 1) : O[X] :=
  (squarePlusSmall v (quadraticChartPhase n s c b)
    (quadraticChartPhase_error_coeff_small v hn s c b hs hc hb hcrit hquad)).comp
    (criticalSheetSubstO v c b hε)

theorem criticalModelPhaseO_map [Infinite K] {n : ℕ} (hn : 1 ≤ n) (s c b : K) (hs : 1 < v s) (hc : v c = 1)
    (hb : v b ^ 2 = 1 / v s ^ (3 * h n + 2))
    (hcrit : (descentPhase n s).derivative.eval c = 0)
    (hquad : s ^ (3 * h n + 2) * c ^ (m n - 2) * b ^ 2 = -1) (hε : v (b / c) ≤ 1) :
    (criticalModelPhaseO v hn s c b hs hc hb hcrit hquad hε).map v.valuationSubring.subtype =
      criticalModelPhase n s c b := by
  rw [criticalModelPhaseO, Polynomial.map_comp, squarePlusSmall_map, criticalModelPhase,
    criticalSheetSubstO, criticalSheetSubst]
  simp

theorem criticalModelPhaseO_reduce [Infinite K] {n : ℕ} (hn : 1 ≤ n) (s c b : K) (hs : 1 < v s)
    (hc : v c = 1) (hb : v b ^ 2 = 1 / v s ^ (3 * h n + 2))
    (hcrit : (descentPhase n s).derivative.eval c = 0)
    (hquad : s ^ (3 * h n + 2) * c ^ (m n - 2) * b ^ 2 = -1) (hε : v (b / c) < 1) :
    (criticalModelPhaseO v hn s c b hs hc hb hcrit hquad hε.le).map (IsLocalRing.residue O) =
      X ^ 2 := by
  rw [criticalModelPhaseO, Polynomial.map_comp, squarePlusSmall_reduce, criticalSheetSubstO]
  have h0 : IsLocalRing.residue O (⟨b / c, hε.le⟩ : O) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr ((mem_maximalIdeal_iff v _).mpr hε)
  simp [h0]

theorem criticalModelPhaseO_natDegree_le [Infinite K] {n : ℕ} (hn : 1 ≤ n) (s c b : K) (hs : 1 < v s)
    (hc : v c = 1) (hb : v b ^ 2 = 1 / v s ^ (3 * h n + 2))
    (hcrit : (descentPhase n s).derivative.eval c = 0)
    (hquad : s ^ (3 * h n + 2) * c ^ (m n - 2) * b ^ 2 = -1) (hε : v (b / c) ≤ 1) :
    (criticalModelPhaseO v hn s c b hs hc hb hcrit hquad hε).natDegree ≤ 2 * D n := by
  rw [← natDegree_map_eq_of_injective (f := v.valuationSubring.subtype) Subtype.val_injective
    (criticalModelPhaseO v hn s c b hs hc hb hcrit hquad hε)]
  have := criticalModelPhaseO_map v hn s c b hs hc hb hcrit hquad hε
  change ((criticalModelPhaseO v hn s c b hs hc hb hcrit hquad hε).map v.valuationSubring.subtype).natDegree ≤ _
  rw [this]
  exact criticalModelPhase_natDegree_le n s c b

/-- The integral origin phase `F_0 ∈ O[Z]`. -/
def originModelPhaseO (n : ℕ) (s : K) (hs : s ≠ 0) (hvs : 1 < v s) : O[X] :=
  squarePlusSmall v (zeroQuadraticChartPhase n s)
    (zeroQuadraticChartPhase_error_coeff_small v n s hs hvs)

theorem originModelPhaseO_map (n : ℕ) (s : K) (hs : s ≠ 0) (hvs : 1 < v s) :
    (originModelPhaseO v n s hs hvs).map v.valuationSubring.subtype = zeroQuadraticChartPhase n s :=
  squarePlusSmall_map v _ _

theorem originModelPhaseO_reduce (n : ℕ) (s : K) (hs : s ≠ 0) (hvs : 1 < v s) :
    (originModelPhaseO v n s hs hvs).map (IsLocalRing.residue O) = X ^ 2 :=
  squarePlusSmall_reduce v _ _

theorem originModelPhaseO_natDegree_le (n : ℕ) (s : K) (hs : s ≠ 0) (hvs : 1 < v s) :
    (originModelPhaseO v n s hs hvs).natDegree ≤ 2 * D n := by
  rw [originModelPhaseO, squarePlusSmall_natDegree]
  exact originModelPhase_natDegree_le n s

end Ree

#print axioms Ree.ComponentModel.criticalModelPhase_spec
#print axioms Ree.ComponentModel.originModelPhase_spec
#print axioms Ree.ComponentModel.criticalModelPhaseO_reduce
#print axioms Ree.ComponentModel.originModelPhaseO_reduce

end Ree.ComponentModel
