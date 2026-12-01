/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperChartNorm
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Polynomial.Degree.Units

/- Unit divisibility for the Gaussian affine chart: its odd cubic pole
forces every determinant norm unit, hence every chart unit, to be
constant. Over geometric algebraically closed constants these units have
all positive roots. This supplies, rather than assumes, the local input
to the proper Gaussian Kummer H¹ comparison. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 3]

private def unitBasis : Module.Basis (Fin 2) K[X] (AffineAlgebra K) :=
  (quadraticKummerPowerBasis (X ^ 3 - X : K[X])).basis.reindex
    (finCongr (quadraticKummerPolynomial_natDegree _))

private theorem unitBasis_apply (i : Fin 2) : unitBasis (K := K) i =
    quadraticKummerGenerator (X ^ 3 - X : K[X]) ^ (i : ℕ) := by
  rw [unitBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    finCongr_symm_apply, Fin.val_cast]
  rfl

private theorem unitBasis_zero : unitBasis (K := K) 0 = 1 := by
  simpa only [unitBasis_apply] using! pow_zero (quadraticKummerGenerator (X ^ 3 - X : K[X]))

private theorem unitBasis_one : unitBasis (K := K) 1 = quadraticKummerGenerator (X ^ 3 - X : K[X]) := by
  simpa only [unitBasis_apply] using! pow_one (quadraticKummerGenerator (X ^ 3 - X : K[X]))

private theorem norm_coordinates (p q : K[X]) :
    Algebra.norm K[X] (p • (1 : AffineAlgebra K) +
      q • quadraticKummerGenerator (X ^ 3 - X : K[X])) = p ^ 2 - (X ^ 3 - X) * q ^ 2 := by
  have h0 : unitBasis (K := K) 0 = 1 := unitBasis_zero
  have h1 : unitBasis (K := K) 1 = quadraticKummerGenerator (X ^ 3 - X : K[X]) := unitBasis_one
  have hm : (p • (1 : AffineAlgebra K) + q • quadraticKummerGenerator (X ^ 3 - X : K[X])) *
      quadraticKummerGenerator (X ^ 3 - X : K[X]) =
        (q * (X ^ 3 - X)) • (1 : AffineAlgebra K) + p • quadraticKummerGenerator (X ^ 3 - X : K[X]) := by
    simp only [Algebra.smul_def, add_mul, mul_one, map_mul]
    linear_combination (algebraMap K[X] (AffineAlgebra K)) q *
      quadraticKummerGenerator_equation (X ^ 3 - X : K[X])
  simp_rw [Algebra.norm_eq_matrix_det (unitBasis (K := K)), Matrix.det_fin_two,
    Algebra.leftMulMatrix_eq_repr_mul, h0, mul_one, h1, hm, map_add, map_smul,
    ← h0, ← h1]
  norm_num [Module.Basis.repr_self_apply, smul_eq_mul] <;> ring

private theorem norm_unit_odd_cubic (p q : K[X])
    (h : IsUnit (p ^ 2 - (X ^ 3 - X) * q ^ 2)) : q = 0 := by
  by_contra hq
  obtain ⟨c, hc, he⟩ := Polynomial.isUnit_iff.mp h
  have ha : (X ^ 3 - X : K[X]).natDegree = 3 := by
    have hlt : (X : K[X]).natDegree < (X ^ 3 : K[X]).natDegree := by
      norm_num [natDegree_X, natDegree_X_pow]
    simpa only [natDegree_X_pow] using natDegree_sub_eq_left_of_natDegree_lt hlt
  have hanz : (X ^ 3 - X : K[X]) ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at ha
    omega
  have hd : ((X ^ 3 - X : K[X]) * q ^ 2).natDegree = 3 + 2 * q.natDegree := by
    rw [natDegree_mul hanz (pow_ne_zero 2 hq), ha, natDegree_pow]
  have heq : p ^ 2 = (X ^ 3 - X) * q ^ 2 + C c := by
    linear_combination -he
  have heqdeg := congrArg Polynomial.natDegree heq
  have hlt : (C c).natDegree < ((X ^ 3 - X : K[X]) * q ^ 2).natDegree := by
    rw [hd, natDegree_C]
    omega
  rw [natDegree_pow, natDegree_add_eq_left_of_natDegree_lt hlt, hd] at heqdeg
  omega

theorem gaussianAffineUnit_constant (u : (AffineAlgebra K)ˣ) :
    ∃ c : Kˣ, u.val = (algebraMap K[X] (AffineAlgebra K)) (C (c : K)) := by
  have hx := (unitBasis (K := K)).sum_equivFun u.val
  rw [Fin.sum_univ_two] at hx
  simp only [unitBasis_zero, unitBasis_one] at hx
  let p := (unitBasis (K := K)).repr u.val 0
  let q := (unitBasis (K := K)).repr u.val 1
  have hf : p • (1 : AffineAlgebra K) + q • quadraticKummerGenerator (X ^ 3 - X : K[X]) = u.val := hx
  have hn : IsUnit (p ^ 2 - (X ^ 3 - X) * q ^ 2) := by
    rw [← norm_coordinates, hf]
    exact u.isUnit.map (Algebra.norm K[X])
  have hq : q = 0 := norm_unit_odd_cubic p q hn
  rw [hq, zero_pow (by decide), mul_zero, sub_zero] at hn
  obtain ⟨c, hc, hp⟩ := Polynomial.isUnit_iff.mp ((isUnit_pow_iff (by decide : 2 ≠ 0)).mp hn)
  refine ⟨hc.unit, ?_⟩
  rw [hc.unit_spec, ← hf, hq]
  simp only [Algebra.smul_def, map_zero, zero_mul, mul_one, add_zero]
  exact congrArg (algebraMap K[X] (AffineAlgebra K)) hp.symm

theorem gaussianAffineUnits_roots [IsAlgClosed K] (m : ℕ) (hm : 0 < m)
    (u : (AffineAlgebra K)ˣ) : ∃ v : (AffineAlgebra K)ˣ, v ^ m = u := by
  obtain ⟨c, hc⟩ := gaussianAffineUnit_constant u
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (c : K) hm
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.ne_of_gt hm)] at hd
    exact c.ne_zero hd.symm
  let v := Units.map ((algebraMap K[X] (AffineAlgebra K)).comp C).toMonoidHom (Units.mk0 d hd0)
  refine ⟨v, Units.ext ?_⟩
  change ((algebraMap K[X] (AffineAlgebra K)) (C d)) ^ m = u.val
  rw [← map_pow, ← map_pow, hd, hc]

end Ladic.GaussianProper
