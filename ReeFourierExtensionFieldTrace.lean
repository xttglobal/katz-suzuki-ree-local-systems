/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeKatzDefiningFieldArithmetic

/-! At every rational parameter over every finite extension of the defining
field, the trace of geometric Frobenius on the original arithmetic action
is the raw Fourier sum over that extension. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module Polynomial
open Ree.DefiningField Katz.PolynomialFourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {K Ω : Type} [Field K] [CharP K 3] [Fintype K] [DecidableEq K]
  [Algebra (ZMod 3) K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
  {n : ℕ} (ℓ : ℕ) [Fact ℓ.Prime]
local notation "T" => primeCoefficientField 3 ℓ
local notation "A" => fourierCoefficientCohomologySheaf (K := K) ℓ n 1

theorem katzExtensionFourier_rank_trace (fourier : PolynomialFourierRankTrace) (hℓ : ℓ ≠ 3)
    (σ : Ω ≃ₐ[K] Ω) (power : ∀ z : Ω, σ z = z^Fintype.card K) :
    IsLisseOfRank A (D n) ∧ ∀ t : K,
      polynomialStalkTrace ℓ σ (rationalPoint t) (point_fixed σ t) A = -definingCoefficientSum ℓ n t := by
  let f := katzPoly (k := K) n
  have degree : f.natDegree = D n := by
    simpa only [prymPhase,C_0,zero_mul,add_zero,f] using prymPhase_degree n (0:K)
  have big : 3 ≤ D n := by
    rw [D_sub_one]
    have h := q_gt_one n
    exact Nat.succ_le_succ (Nat.mul_le_mul h (show 1 ≤ q n - 1 by omega))
  have prime : ¬3 ∣ D n := by rw [Nat.dvd_iff_mod_eq_zero]; have := D_mod_three n; omega
  obtain ⟨rank,tr⟩ := fourier (k := K) (Ω := Ω) ℓ hℓ f
    (by simpa only [degree] using big) (by simpa only [degree] using prime)
  have eq : twistedPolynomialSheaf ℓ f = A := quadraticFourier_original ℓ n
  rw [degree,eq] at rank
  exact ⟨rank,fun t => tr σ power t _ rfl _ _ eq.symm⟩

variable (hn : 1 ≤ n) [Algebra (FieldOf n) K] [Algebra.IsSeparable (FieldOf n) K]

local notation "proj" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap (FieldOf n) K)))
local notation "x" => rationalPoint (Ω := Ω)
local notation "y" => reeOriginalFourierPoint (reeOriginalKummerPoint hn) ≫ reeAffineDefiningFieldProjection n
local notation "AQ" => reeDefiningFieldFourierSheaf (n := n) ℓ

def extensionFourierFrobenius (σ : Ω ≃ₐ[K] Ω) (t : K)
    (r : finiteEtaleGeometricFiber (x t ≫ proj) ≅ finiteEtaleGeometricFiber y) : FiniteEtaleFundamentalGroup y :=
  Aut.autMulEquivOfIso r (finiteEtaleBaseChangeFundamentalGroupMap proj (x t)
    (finiteEtaleFiberPrecompose (x t) (krullFieldSpecIso σ).symm (point_fixed σ t)))

theorem extensionFourierFrobenius_trace (std : PointedLisseFunctoriality ℓ T) (fourier : PolynomialFourierRankTrace) (hℓ : ℓ ≠ 3)
    (σ : Ω ≃ₐ[K] Ω) (power : ∀ z : Ω, σ z = z^Fintype.card K) (t : K)
    (r : finiteEtaleGeometricFiber (x t ≫ proj) ≅ finiteEtaleGeometricFiber y)
    (ell : IsUnit (ℓ : Polynomial (FieldOf n))) (lisse : IsLisseOfRank AQ (D n)) :
    LinearMap.trace T _ ((definingFieldRealizedPointed hn ℓ std ell lisse).action
      (extensionFourierFrobenius hn σ t r)) = -definingCoefficientSum ℓ n t := by
  let result := katzExtensionFourier_rank_trace (n := n) ℓ fourier hℓ σ power
  let rank := result.1
  have raw := result.2
  letI := reeGoodCoefficientPrime ℓ K hℓ
  have ellK : IsUnit (ℓ : K[X]) := by
    rw [← map_natCast (C : K →+* K[X])]
    exact ((isUnit_iff_ne_zero).mpr (NeZero.ne (ℓ : K))).map C
  let g := finiteEtaleFiberPrecompose (x t) (krullFieldSpecIso σ).symm (point_fixed σ t)
  let f := finiteEtaleBaseChangeFundamentalGroupMap proj (x t)
  obtain ⟨e⟩ := Katz.PointedLisseFunctoriality.onePullback std proj (x t) AQ A (D n) ell ellK lisse rank
    (fourierCohomology_separableConstants (K := FieldOf n) (Ω := K) ℓ n 1)
  have traceEq := (LinearMap.trace_conj' _ e.toLinearEquiv).symm.trans
    (congrArg (LinearMap.trace T _) (e.conj_apply_self g))
  exact (std.pathTrace (x t ≫ proj) y r AQ (D n) ell lisse (f g)).trans (traceEq.trans
    ((congrArg (LinearMap.trace T _) ((std.realization (x t) A (D n) ellK rank).atPoint
      (krullFieldSpecIso σ).symm (point_fixed σ t))).trans (raw t)))

end Ree.RationalEquationField
