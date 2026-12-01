/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentQuadraticChartNontrivial
import Ladic.QuadraticKummerDeck
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/- Kummer presentation and nontrivial C2 automorphism of the chart
field. It negates both the Kummer root and the quadratic chart scale,
while fixing s and the exact centre. -/
noncomputable section
namespace Ree.LaurentTower
open Polynomial Ladic
set_option autoImplicit false

theorem quadraticKummerConjugate_generator_neg {K L : Type*} [Field K] [Field L] [Algebra K L]
    (alpha : K) (e : QuadraticKummerAlgebra alpha ≃ₐ[K] L) :
    (e.symm.trans ((quadraticKummerDeckEquiv alpha (-1)).trans e))
      (e (quadraticKummerGenerator alpha)) = -e (quadraticKummerGenerator alpha) := by
  simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  have hd : quadraticKummerDeckEquiv alpha (-1) (quadraticKummerGenerator alpha) =
      -quadraticKummerGenerator alpha := by
    change quadraticKummerDeck alpha (-1) (quadraticKummerGenerator alpha) = _
    rw [quadraticKummerDeck_generator]
    norm_num
  exact (congrArg e hd).trans (e.map_neg (quadraticKummerGenerator alpha))

def originalQuadraticChartKummerParameter {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) : firstField n :=
  originalFirstClusterS n * originalExactCriticalCenter hn eta a

theorem originalQuadraticChartKummerPolynomial_irreducible {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    Irreducible (quadraticKummerPolynomial (originalQuadraticChartKummerParameter hn eta a)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [quadraticKummerPolynomial_natDegree]
    decide
  · intro x hx
    have he : x ^ 2 = originalQuadraticChartKummerParameter hn eta a := by
      simpa only [IsRoot, eval, quadraticKummerPolynomial_eval₂, RingHom.id_apply,
        sub_eq_zero] using hx
    exact originalFirstPoleTimesCritical_no_square hn eta a x he

theorem originalQuadraticChartKummerRoot_equation {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalQuadraticChartKummerRoot hn eta a ^ 2 =
      algebraMap (firstField n) (originalQuadraticChartField hn eta a)
        (originalQuadraticChartKummerParameter hn eta a) :=
  (originalQuadraticChartKummerRoot_square hn eta a).trans
    ((algebraMap (firstField n) (originalQuadraticChartField hn eta a)).map_mul
      (originalFirstClusterS n) (originalExactCriticalCenter hn eta a)).symm

def originalQuadraticChartKummerHom {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    QuadraticKummerAlgebra (originalQuadraticChartKummerParameter hn eta a) →ₐ[firstField n]
      originalQuadraticChartField hn eta a :=
  quadraticKummerLift (originalQuadraticChartKummerParameter hn eta a)
    (originalQuadraticChartKummerRoot hn eta a) (originalQuadraticChartKummerRoot_equation hn eta a)

def originalQuadraticChartKummerEquiv {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    QuadraticKummerAlgebra (originalQuadraticChartKummerParameter hn eta a) ≃ₐ[firstField n]
      originalQuadraticChartField hn eta a := by
  letI : Fact (Irreducible (quadraticKummerPolynomial
    (originalQuadraticChartKummerParameter hn eta a))) :=
      ⟨originalQuadraticChartKummerPolynomial_irreducible hn eta a⟩
  let f := originalQuadraticChartKummerHom hn eta a
  have hf : Function.Injective f := f.toRingHom.injective
  have hdim := (quadraticKummerAlgebra_finrank (originalQuadraticChartKummerParameter hn eta a)).trans
    (originalQuadraticChartField_degree_two hn eta a).symm
  exact AlgEquiv.ofBijective f ⟨hf,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := f.toLinearMap)).mp hf⟩

theorem originalQuadraticChartKummerEquiv_generator {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalQuadraticChartKummerEquiv hn eta a
      (quadraticKummerGenerator (originalQuadraticChartKummerParameter hn eta a)) =
      originalQuadraticChartKummerRoot hn eta a := by
  change originalQuadraticChartKummerHom hn eta a
    (quadraticKummerGenerator (originalQuadraticChartKummerParameter hn eta a)) = _
  exact quadraticKummerLift_generator (originalQuadraticChartKummerParameter hn eta a)
    (originalQuadraticChartKummerRoot hn eta a) (originalQuadraticChartKummerRoot_equation hn eta a)

def originalQuadraticChartInvolution {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalQuadraticChartField hn eta a ≃ₐ[firstField n] originalQuadraticChartField hn eta a :=
  (originalQuadraticChartKummerEquiv hn eta a).symm.trans
    ((quadraticKummerDeckEquiv (originalQuadraticChartKummerParameter hn eta a) (-1)).trans
      (originalQuadraticChartKummerEquiv hn eta a))

theorem originalQuadraticChartInvolution_KummerRoot {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalQuadraticChartInvolution hn eta a (originalQuadraticChartKummerRoot hn eta a) =
      -originalQuadraticChartKummerRoot hn eta a := by
  have he := originalQuadraticChartKummerEquiv_generator hn eta a
  calc
    _ = originalQuadraticChartInvolution hn eta a
        (originalQuadraticChartKummerEquiv hn eta a
          (quadraticKummerGenerator (originalQuadraticChartKummerParameter hn eta a))) :=
      congrArg (originalQuadraticChartInvolution hn eta a) he.symm
    _ = -(originalQuadraticChartKummerEquiv hn eta a)
        (quadraticKummerGenerator (originalQuadraticChartKummerParameter hn eta a)) :=
      quadraticKummerConjugate_generator_neg (originalQuadraticChartKummerParameter hn eta a)
        (originalQuadraticChartKummerEquiv hn eta a)
    _ = _ := congrArg Neg.neg he

theorem originalQuadraticChartInvolution_scale {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalQuadraticChartInvolution hn eta a (originalQuadraticChartScale hn eta a) =
      -originalQuadraticChartScale hn eta a := by
  let sigma := originalQuadraticChartInvolution hn eta a
  let phi := algebraMap (firstField n) (originalQuadraticChartField hn eta a)
  let s := originalQuadraticChartS hn eta a
  let c := originalQuadraticChartCenter hn eta a
  let i := phi (originalQuadraticChartSqrtMinusOne n)
  let D := i * s ^ ((3 * h n + 3) / 2) * c ^ ((m n - 1) / 2)
  have hi0 : originalQuadraticChartSqrtMinusOne n ≠ 0 := by
    intro hz
    have he := originalQuadraticChartSqrtMinusOne_square n
    rw [hz, zero_pow (by decide)] at he
    exact (neg_ne_zero.mpr one_ne_zero) he.symm
  have hs0 : s ≠ 0 := (map_ne_zero phi).mpr (originalFirstClusterS_ne_zero n)
  have hc0 : c ≠ 0 := by
    intro hz
    have hv := originalQuadraticChart_center_value hn eta a
    change originalQuadraticChartValuation hn eta a c = 1 at hv
    rw [hz, map_zero] at hv
    exact zero_ne_one hv
  have hD : D ≠ 0 := mul_ne_zero
    (mul_ne_zero ((map_ne_zero phi).mpr hi0) (pow_ne_zero _ hs0)) (pow_ne_zero _ hc0)
  have ht := originalQuadraticChartInvolution_KummerRoot hn eta a
  simp only [originalQuadraticChartKummerRoot, originalQuadraticChartS, originalQuadraticChartCenter,
    map_mul, map_pow, AlgEquiv.commutes] at ht
  apply mul_right_cancel₀ hD
  change sigma (originalQuadraticChartScale hn eta a) * D = -originalQuadraticChartScale hn eta a * D
  dsimp only [D, i, s, c, sigma, phi, originalQuadraticChartS, originalQuadraticChartCenter]
  linear_combination ht

end Ree.LaurentTower
