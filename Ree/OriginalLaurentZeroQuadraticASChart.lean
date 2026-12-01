/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentCriticalLiftPolynomial
import Ree.OriginalLaurentFirstCoordinatePoleBase
import Ree.OriginalLaurentQuadraticASChartModel
import Mathlib.Tactic

/- The additional chart at zero in the original pole field. Its
X-coordinate requires no new extension. The unchanged original phase has a
valuation-ring AS model with Gaussian special fibre. This is physical
local-model input, without a stable-component or nearby cycle/cohomology
realization hypothesis. -/
noncomputable section
namespace Ree
open Polynomial
set_option autoImplicit false
variable {K G : Type*} [Field K] [CharP K 3] [LinearOrderedCommGroupWithZero G]

def zeroQuadraticChartW (n : ℕ) (s : K) : K[X] := C ((s ^ a n)⁻¹) * X ^ 2
def zeroQuadraticChartPhase (n : ℕ) (s : K) : K[X] :=
  (descentPhase n s).comp (zeroQuadraticChartW n s)
def zeroQuadraticChartPolarScale (n : ℕ) (s : K) : K := s / (s ^ a n) ^ e n
def zeroQuadraticChartError (n : ℕ) (s : K) : K[X] :=
  (phasePoly n).comp (C (zeroQuadraticChartPolarScale n s) * X ^ (2 * e n))

theorem zeroQuadraticChartPolarScale_inverse (n : ℕ) (s : K) (hs : s ≠ 0) :
    zeroQuadraticChartPolarScale n s = (s ^ (D n - 1))⁻¹ := by
  unfold zeroQuadraticChartPolarScale
  rw [← pow_mul, Nat.mul_comm (a n) (e n), ← D_eq_e_mul_a]
  have hD : D n = (D n - 1) + 1 := by
    have := D_sub_one n
    omega
  have hp : s ^ D n = s ^ (D n - 1) * s :=
    (congrArg (fun N : ℕ => s ^ N) hD).trans (pow_succ s (D n - 1))
  rw [hp]
  field_simp [hs] <;> ring

theorem zeroQuadraticChartPhase_normalizes (n : ℕ) (s : K) (hs : s ≠ 0) :
    zeroQuadraticChartPhase n s = X ^ 2 + zeroQuadraticChartError n s := by
  have hc : (C s * X ^ e n).comp (zeroQuadraticChartW n s) =
      C (zeroQuadraticChartPolarScale n s) * X ^ (2 * e n) := by
    simp only [mul_comp, C_comp, pow_comp, X_comp, zeroQuadraticChartW,
      mul_pow, ← C_pow, ← pow_mul, ← C_mul, zeroQuadraticChartPolarScale,
      div_eq_mul_inv, inv_pow]
    rw [← mul_assoc, ← C_mul]
  have hl : (C (s ^ a n) * X).comp (zeroQuadraticChartW n s) = X ^ 2 := by
    simp only [mul_comp, C_comp, X_comp, zeroQuadraticChartW, ← mul_assoc,
      ← C_mul, mul_inv_cancel₀ (pow_ne_zero _ hs), C_1, one_mul]
  unfold zeroQuadraticChartPhase
  rw [descentPhase_eq, add_comp, comp_assoc, hc, hl]
  exact add_comm _ _

private theorem strictMonomial_coeff (v : Valuation K G) (t : K) (N i : ℕ)
    (ht : v t < 1) : v ((C t * X ^ N).coeff i) < 1 := by
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs
  · simpa only [mul_one] using ht
  · simpa only [mul_zero, map_zero] using (zero_lt_one : (0 : G) < 1)

theorem zeroQuadraticChartPhase_error_coeff_small (v : Valuation K G) (n : ℕ) (s : K)
    (hs : s ≠ 0) (hvs : 1 < v s) (i : ℕ) :
    v ((zeroQuadraticChartPhase n s - X ^ 2).coeff i) < 1 := by
  have hD : 0 < D n - 1 := by
    have hd := D_sub_one n
    have hq := q_gt_one n
    have hp : 0 < q n * (q n - 1) := Nat.mul_pos (q_pos n) (Nat.sub_pos_of_lt hq)
    omega
  have ht : v (zeroQuadraticChartPolarScale n s) < 1 := by
    rw [zeroQuadraticChartPolarScale_inverse n s hs, map_inv₀, map_pow]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hvs (Nat.ne_of_gt hD))
  have hp (N : ℕ) (hN : 0 < N) :
      v (((C (zeroQuadraticChartPolarScale n s) * X ^ (2 * e n)) ^ N).coeff i) < 1 := by
    rw [mul_pow, ← C_pow, ← pow_mul]
    exact strictMonomial_coeff v _ _ i (by
      rw [map_pow]
      exact pow_lt_one₀ zero_le ht (Nat.ne_of_gt hN))
  have h1 := hp (a n) (by unfold a; omega)
  have h2 := hp (3 * h n + 2) (by omega)
  have h3 := hp (2 * h n + 1) (by omega)
  have h4 := hp 1 (by decide)
  simp only [pow_one] at h4
  have he : zeroQuadraticChartPhase n s - X ^ 2 = zeroQuadraticChartError n s := by
    rw [zeroQuadraticChartPhase_normalizes n s hs]
    ring
  rw [he, zeroQuadraticChartError, phasePoly]
  simp only [sub_comp, pow_comp, X_comp, coeff_sub]
  exact v.map_sub_lt (v.map_sub_lt (v.map_sub_lt h1 h2) h3) h4

theorem zeroQuadraticChartPhase_reflection (n : ℕ) (s : K) :
    (zeroQuadraticChartPhase n s).comp (-X) = zeroQuadraticChartPhase n s := by
  unfold zeroQuadraticChartPhase
  rw [comp_assoc]
  congr 1
  simp only [zeroQuadraticChartW, mul_comp, C_comp, pow_comp, X_comp, pow_two, neg_mul_neg]

def zeroQuadraticChartXScale (n : ℕ) (s : K) : K := (s ^ ((a n - 1) / 2))⁻¹

private theorem a_half_identity (n : ℕ) : 2 * ((a n - 1) / 2) + 1 = a n := by
  obtain ⟨u, hu⟩ := odd_q n
  have hh : Odd (h n) := by unfold h; exact Odd.pow (by decide)
  obtain ⟨v, hv⟩ := hh
  unfold a
  omega

theorem zeroQuadraticChartXScale_square (n : ℕ) (s : K) (hs : s ≠ 0) :
    zeroQuadraticChartXScale n s ^ 2 = s / s ^ a n := by
  unfold zeroQuadraticChartXScale
  rw [inv_pow, ← pow_mul, Nat.mul_comm _ 2]
  have ha : a n = 2 * ((a n - 1) / 2) + 1 := (a_half_identity n).symm
  have hp : s ^ a n = s ^ (2 * ((a n - 1) / 2)) * s :=
    (congrArg (fun N : ℕ => s ^ N) ha).trans (pow_succ s (2 * ((a n - 1) / 2)))
  rw [hp]
  field_simp [hs] <;> ring

theorem zeroQuadraticChartKummer_coordinate (n : ℕ) (s : K) (hs : s ≠ 0) :
    (C (zeroQuadraticChartXScale n s) * X) ^ 2 = C s * zeroQuadraticChartW n s := by
  simp only [mul_pow, ← C_pow, zeroQuadraticChartXScale_square n s hs,
    zeroQuadraticChartW, ← mul_assoc, ← C_mul, div_eq_mul_inv]

theorem zeroQuadraticChartPhase_map {L : Type*} [Field L] [CharP L 3]
    (phi : K →+* L) (n : ℕ) (s : K) :
    (zeroQuadraticChartPhase n s).map phi = zeroQuadraticChartPhase n (phi s) := by
  unfold zeroQuadraticChartPhase
  rw [Polynomial.map_comp, descentPhase_map]
  simp only [zeroQuadraticChartW, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, map_inv₀, map_pow]

namespace LaurentTower
open Ladic AlgebraicGeometry CategoryTheory
open scoped TensorProduct
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def originalZeroChartS (n : ℕ) : OriginalPoleBase n :=
  ⟨HahnSeries.C (originalClusterDelta n)⟩ *
    (⟨HahnSeries.single (1 : ℤ) (1 : Constants n)⟩ : OriginalPoleBase n)⁻¹

theorem originalZeroChartS_firstField (n : ℕ) :
    originalPoleBaseFirstEmbedding n (originalZeroChartS n) = originalFirstClusterS n := by
  apply Subtype.ext
  change algebraMap (OriginalPoleBase n) (Extension n) (originalZeroChartS n) = originalClusterS n
  rw [originalZeroChartS, map_mul, map_inv₀, originalPoleBase_constant, originalPoleBase_parameter,
    inv_inv]
  rfl

def originalZeroChartValuation (n : ℕ) : Valuation (OriginalPoleBase n) (valuationRing n).ValueGroup :=
  (firstCoordinateValuation n).comap (originalPoleBaseFirstEmbedding n)

private theorem originalZeroChartS_nonzero (n : ℕ) : originalZeroChartS n ≠ 0 := by
  intro h
  have he := originalZeroChartS_firstField n
  rw [h, map_zero] at he
  exact originalFirstClusterS_ne_zero n he.symm

private theorem originalZeroChartS_value (n : ℕ) : 1 < originalZeroChartValuation n (originalZeroChartS n) := by
  change 1 < firstCoordinateValuation n (originalPoleBaseFirstEmbedding n (originalZeroChartS n))
  rw [originalZeroChartS_firstField]
  exact originalFirstClusterS_value_gt_one n

def originalZeroChartPhase (n : ℕ) : (OriginalPoleBase n)[X] :=
  zeroQuadraticChartPhase n (originalZeroChartS n)

theorem originalZeroChartPhase_firstField (n : ℕ) :
    (originalZeroChartPhase n).map (originalPoleBaseFirstEmbedding n) =
      (descentPhase n (originalFirstClusterS n)).comp
        (C ((originalFirstClusterS n ^ a n)⁻¹) * X ^ 2) := by
  rw [originalZeroChartPhase, zeroQuadraticChartPhase_map, originalZeroChartS_firstField]
  rfl

theorem originalZeroChartPhase_error_coeff_small (n i : ℕ) :
    originalZeroChartValuation n ((originalZeroChartPhase n - X ^ 2).coeff i) < 1 :=
  zeroQuadraticChartPhase_error_coeff_small (originalZeroChartValuation n) n (originalZeroChartS n)
    (originalZeroChartS_nonzero n) (originalZeroChartS_value n) i

theorem originalZeroChartKummer_coordinate (n : ℕ) :
    (C (zeroQuadraticChartXScale n (originalZeroChartS n)) * X) ^ 2 =
      C (originalZeroChartS n) * zeroQuadraticChartW n (originalZeroChartS n) :=
  zeroQuadraticChartKummer_coordinate n (originalZeroChartS n) (originalZeroChartS_nonzero n)

abbrev originalZeroChartIntegers (n : ℕ) := (originalZeroChartValuation n).valuationSubring
abbrev originalZeroChartResidue (n : ℕ) := IsLocalRing.ResidueField (originalZeroChartIntegers n)

instance originalZeroChartIntegers_charP (n : ℕ) : CharP (originalZeroChartIntegers n) 3 :=
  (originalZeroChartIntegers n).subtype.charP Subtype.val_injective 3
instance originalZeroChartResidue_charP (n : ℕ) : CharP (originalZeroChartResidue n) 3 :=
  CharP.of_ringHom_of_ne_zero (IsLocalRing.residue (originalZeroChartIntegers n)) 3 (by decide)

def originalZeroChartIntegralPhase (n : ℕ) : (originalZeroChartIntegers n)[X] :=
  valuationQuadraticIntegralPhase (originalZeroChartValuation n) (originalZeroChartPhase n)
    (originalZeroChartPhase_error_coeff_small n)

theorem originalZeroChartIntegralPhase_generic (n : ℕ) :
    (originalZeroChartIntegralPhase n).map (originalZeroChartIntegers n).subtype = originalZeroChartPhase n :=
  valuationQuadraticIntegralPhase_generic _ _ _
theorem originalZeroChartIntegralPhase_special (n : ℕ) :
    (originalZeroChartIntegralPhase n).map (IsLocalRing.residue (originalZeroChartIntegers n)) = X ^ 2 :=
  valuationQuadraticIntegralPhase_special _ _ _

abbrev originalZeroASChartAlgebra (n : ℕ) := PrimeASAlgebra 3 (originalZeroChartIntegralPhase n)

theorem originalZeroASChartAlgebra_finiteEtale (n : ℕ) :
    Algebra.Etale (originalZeroChartIntegers n)[X] (originalZeroASChartAlgebra n) ∧
      Module.Finite (originalZeroChartIntegers n)[X] (originalZeroASChartAlgebra n) ∧
      Module.Free (originalZeroChartIntegers n)[X] (originalZeroASChartAlgebra n) ∧
      Module.finrank (originalZeroChartIntegers n)[X] (originalZeroASChartAlgebra n) = 3 :=
  ⟨inferInstance, inferInstance, inferInstance, primeASAlgebra_finrank 3 _⟩

def originalZeroASChartScheme (n : ℕ) : Scheme := primeASCover 3 (originalZeroChartIntegralPhase n)
def originalZeroASChartSchemeMap (n : ℕ) :
    originalZeroASChartScheme n ⟶ Spec (.of (originalZeroChartIntegers n)[X]) :=
  primeASCoverMap 3 (originalZeroChartIntegralPhase n)

theorem originalZeroASChartScheme_finiteEtale (n : ℕ) :
    IsFinite (originalZeroASChartSchemeMap n) ∧ Etale (originalZeroASChartSchemeMap n) ∧
      Surjective (originalZeroASChartSchemeMap n) := by
  change IsFinite (primeASCoverMap 3 (originalZeroChartIntegralPhase n)) ∧
    Etale (primeASCoverMap 3 (originalZeroChartIntegralPhase n)) ∧
    Surjective (primeASCoverMap 3 (originalZeroChartIntegralPhase n))
  exact ⟨primeASCover_finite 3 _, primeASCover_etale 3 _, primeASCover_surjective 3 _⟩

instance (priority := 2000) originalZeroChartResiduePolynomialAlgebra (n : ℕ) :
    Algebra (originalZeroChartIntegers n)[X] (originalZeroChartResidue n)[X] :=
  (Polynomial.mapRingHom (IsLocalRing.residue (originalZeroChartIntegers n))).toAlgebra
instance (priority := 2000) originalZeroChartResiduePolynomialModule (n : ℕ) :
    Module (originalZeroChartIntegers n)[X] (originalZeroChartResidue n)[X] :=
  @Algebra.toModule _ _ _ _ (originalZeroChartResiduePolynomialAlgebra n)

abbrev originalZeroASChartSpecialAlgebra (n : ℕ) :=
  (originalZeroChartResidue n)[X] ⊗[(originalZeroChartIntegers n)[X]] originalZeroASChartAlgebra n

def originalZeroASChartSpecialEquiv (n : ℕ) :
    originalZeroASChartSpecialAlgebra n ≃ₐ[(originalZeroChartResidue n)[X]]
      PrimeASAlgebra 3 (X ^ 2 : (originalZeroChartResidue n)[X]) :=
  polynomialPrimeASSpecialization (R := originalZeroChartIntegers n) (K := originalZeroChartResidue n)
    3 (IsLocalRing.residue (originalZeroChartIntegers n)) (originalZeroChartIntegralPhase n) (X ^ 2)
    rfl (originalZeroChartIntegralPhase_special n)

def originalZeroASChartSpecialSchemeIso (n : ℕ) :
    Spec (.of (originalZeroASChartSpecialAlgebra n)) ≅
      primeASCover 3 (X ^ 2 : (originalZeroChartResidue n)[X]) :=
  Scheme.Spec.mapIso (originalZeroASChartSpecialEquiv n).symm.toRingEquiv.toCommRingCatIso.op

end LaurentTower
end Ree
