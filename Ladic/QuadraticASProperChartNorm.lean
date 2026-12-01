/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperCharts
import Ladic.QuadraticKummerDeck
import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/- The determinant norm on both finite quadratic Gaussian charts is the
product of a section with its reversal. This is the coefficient identity
required by the geometric unit-sheaf norm and the subsequent Picard/Tate
inversion argument. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial
set_option autoImplicit false

private def quadraticBasis {A : Type*} [CommRing A] [Nontrivial A] (a : A) :
    Module.Basis (Fin 2) A (QuadraticKummerAlgebra a) :=
  (quadraticKummerPowerBasis a).basis.reindex (finCongr (quadraticKummerPolynomial_natDegree a))

private theorem quadraticBasis_apply {A : Type*} [CommRing A] [Nontrivial A]
    (a : A) (i : Fin 2) : quadraticBasis a i = quadraticKummerGenerator a ^ (i : ℕ) := by
  rw [quadraticBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    finCongr_symm_apply, Fin.val_cast]
  rfl

private theorem quadraticBasis_zero {A : Type*} [CommRing A] [Nontrivial A] (a : A) :
    quadraticBasis a 0 = 1 := by simpa only [quadraticBasis_apply] using! pow_zero (quadraticKummerGenerator a)

private theorem quadraticBasis_one {A : Type*} [CommRing A] [Nontrivial A] (a : A) :
    quadraticBasis a 1 = quadraticKummerGenerator a := by
  simpa only [quadraticBasis_apply] using! pow_one (quadraticKummerGenerator a)

private theorem quadratic_mul_generator {A : Type*} [CommRing A] [Nontrivial A]
    (a p q : A) : (p • (1 : QuadraticKummerAlgebra a) + q • quadraticKummerGenerator a) *
      quadraticKummerGenerator a = (q * a) • (1 : QuadraticKummerAlgebra a) + p • quadraticKummerGenerator a := by
  simp only [Algebra.smul_def, add_mul, mul_one, map_mul]
  linear_combination (algebraMap A (QuadraticKummerAlgebra a)) q * quadraticKummerGenerator_equation a

private theorem quadratic_norm_coordinates {A : Type*} [CommRing A] [Nontrivial A]
    (a p q : A) : Algebra.norm A (p • (1 : QuadraticKummerAlgebra a) + q • quadraticKummerGenerator a) =
      p ^ 2 - a * q ^ 2 := by
  simp_rw [Algebra.norm_eq_matrix_det (quadraticBasis a), Matrix.det_fin_two,
    Algebra.leftMulMatrix_eq_repr_mul, quadraticBasis_zero, mul_one, quadraticBasis_one,
    quadratic_mul_generator, map_add, map_smul, ← quadraticBasis_zero a, ← quadraticBasis_one a]
  norm_num [Module.Basis.repr_self_apply, smul_eq_mul] <;> ring

private theorem quadratic_norm_reversal {A : Type*} [CommRing A] [Nontrivial A]
    (a : A) (x : QuadraticKummerAlgebra a) :
    algebraMap A (QuadraticKummerAlgebra a) (Algebra.norm A x) =
      x * quadraticKummerDeckEquiv a (-1) x := by
  have hx := (quadraticBasis a).sum_equivFun x
  rw [Fin.sum_univ_two] at hx
  simp only [quadraticBasis_zero, quadraticBasis_one] at hx
  let p := (quadraticBasis a).repr x 0
  let q := (quadraticBasis a).repr x 1
  have hf : p • (1 : QuadraticKummerAlgebra a) + q • quadraticKummerGenerator a = x := hx
  have hd : quadraticKummerDeckEquiv a (-1) (quadraticKummerGenerator a) = -quadraticKummerGenerator a := by
    change quadraticKummerDeck a (-1) (quadraticKummerGenerator a) = _
    rw [quadraticKummerDeck_generator]
    norm_num
  rw [← hf, quadratic_norm_coordinates]
  simp only [map_sub, map_mul, map_pow, map_add, map_smul, map_one, hd,
    Algebra.smul_def, mul_one, AlgEquiv.commutes]
  have he := quadraticKummerGenerator_equation a
  linear_combination he * ((algebraMap A (QuadraticKummerAlgebra a)) q) ^ 2

variable {K : Type} [Field K] [CharP K 3]

theorem affineChart_norm_reversal (x : AffineAlgebra K) :
    algebraMap K[X] (AffineAlgebra K) (Algebra.norm K[X] x) =
      x * quadraticKummerDeckEquiv (X ^ 3 - X : K[X]) (-1) x :=
  quadratic_norm_reversal _ x

theorem infinityChart_norm_reversal (x : InfinityAlgebra K) :
    algebraMap K[X] (InfinityAlgebra K) (Algebra.norm K[X] x) =
      x * quadraticKummerDeckEquiv (X - X ^ 3 : K[X]) (-1) x :=
  quadratic_norm_reversal _ x

end Ladic.GaussianProper
