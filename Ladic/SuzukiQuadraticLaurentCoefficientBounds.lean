/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SuzukiQuadraticLaurentTails
import Ladic.LaurentSupportWindow

/-! Infinity-chart polynomial coordinates and exponent bounds in the affine
Laurent basis. These bounds let a projection descend through the Cech
boundary. -/
noncomputable section
namespace Suzuki
open Polynomial LaurentPolynomial Ladic
variable {K : Type} [Field K] (n : ℕ)

def quadraticInfinityPolynomialOverlapAlgHom : K[X] →ₐ[K] QuadraticAffineOverlap K n :=
  (quadraticCoherentInfinityToOverlapAlgHom (K := K) n).comp
    (IsScalarTower.toAlgHom K K[X] (QuadraticInfinityAlgebra K n))

def quadraticNegativePolynomialOverlapAlgHom : K[X] →ₐ[K] QuadraticAffineOverlap K n :=
  (IsScalarTower.toAlgHom K (LaurentPolynomial K) (QuadraticAffineOverlap K n)).comp
    (LaurentPolynomial.invert.toAlgHom.comp Polynomial.toLaurentAlg)

theorem quadraticInfinityPolynomialOverlap_eq :
    quadraticInfinityPolynomialOverlapAlgHom (K := K) n =
      quadraticNegativePolynomialOverlapAlgHom (K := K) n := by
  apply Polynomial.algHom_ext
  change quadraticCoherentInfinityToOverlap (K := K) n (quadraticInfinityZ (K := K) n) =
    quadraticLaurentBaseMap (K := K) n (LaurentPolynomial.invert (X : K[X]).toLaurent)
  rw [quadraticCoherentInfinityToOverlap_Z, Polynomial.toLaurent_X,
    LaurentPolynomial.invert_T]
  simpa only [Nat.cast_one, pow_one] using (quadraticLaurentBaseMap_T_neg (K := K) n 1).symm

theorem quadraticInfinityPolynomialOverlap_apply (p : K[X]) :
    quadraticCoherentInfinityToOverlap (K := K) n
        (algebraMap K[X] (QuadraticInfinityAlgebra K n) p) =
      quadraticLaurentBaseMap (K := K) n (LaurentPolynomial.invert p.toLaurent) :=
  AlgHom.congr_fun (quadraticInfinityPolynomialOverlap_eq (K := K) n) p

theorem quadraticInfinityBasisTwo_decomposition (y : QuadraticInfinityAlgebra K n) :
    y = algebraMap K[X] (QuadraticInfinityAlgebra K n)
          ((quadraticInfinityBasisTwo (K := K) n).repr y 0) +
        algebraMap K[X] (QuadraticInfinityAlgebra K n)
          ((quadraticInfinityBasisTwo (K := K) n).repr y 1) * quadraticInfinityW (K := K) n := by
  have h := (quadraticInfinityBasisTwo (K := K) n).sum_repr y
  simpa only [Fin.sum_univ_two, quadraticInfinityBasisTwo_zero,
    quadraticInfinityBasisTwo_one, Algebra.smul_def, mul_one] using h.symm

theorem quadraticInfinityImage_laurentCombination (y : QuadraticInfinityAlgebra K n) :
    quadraticCoherentInfinityToOverlap (K := K) n y =
      (LaurentPolynomial.invert ((quadraticInfinityBasisTwo (K := K) n).repr y 0).toLaurent) •
        quadraticLaurentBasisTwo (K := K) n 0 +
      (LaurentPolynomial.invert ((quadraticInfinityBasisTwo (K := K) n).repr y 1).toLaurent *
        T (-((h n + 1 : ℕ) : ℤ))) • quadraticLaurentBasisTwo (K := K) n 1 := by
  conv_lhs => rw [quadraticInfinityBasisTwo_decomposition (K := K) n y]
  rw [map_add, map_mul, quadraticInfinityPolynomialOverlap_apply,
    quadraticInfinityPolynomialOverlap_apply, quadraticCoherentInfinityToOverlap_W,
    quadraticLaurentBasisTwo_zero, quadraticLaurentBasisTwo_one]
  change quadraticLaurentBaseMap (K := K) n _ + quadraticLaurentBaseMap (K := K) n _ *
    (quadraticAffineOverlapV (K := K) n * quadraticAffineOverlapUInv (K := K) n ^ (h n + 1)) =
    quadraticLaurentBaseMap (K := K) n _ * 1 + quadraticLaurentBaseMap (K := K) n (_ * _) * quadraticAffineOverlapV (K := K) n
  rw [map_mul, quadraticLaurentBaseMap_T_neg, mul_one]
  ring

theorem quadraticInfinityImage_laurentCoordinate_one (y : QuadraticInfinityAlgebra K n) :
    (quadraticLaurentBasisTwo (K := K) n).repr
        (quadraticCoherentInfinityToOverlap (K := K) n y) 1 =
      LaurentPolynomial.invert ((quadraticInfinityBasisTwo (K := K) n).repr y 1).toLaurent *
        T (-((h n + 1 : ℕ) : ℤ)) := by
  rw [quadraticInfinityImage_laurentCombination]
  simp

theorem quadraticNegativePolynomial_mem_above (p : K[X]) :
    LaurentPolynomial.invert p.toLaurent ∈ laurentAbove K 0 := by
  intro z hz
  have hcoeff : p.toLaurent.coeff (-z) ≠ 0 := by
    have hh := Finsupp.mem_support_iff.mp hz
    change (LaurentPolynomial.invert p.toLaurent).coeff z ≠ 0 at hh
    simpa only [LaurentPolynomial.invert_apply] using hh
  have h := toLaurent_mem_below K p (Finsupp.mem_support_iff.mpr hcoeff)
  change 0 ≤ -z at h
  change z ≤ 0
  omega

theorem quadraticInfinityImage_laurentCoordinate_bound (y : QuadraticInfinityAlgebra K n) :
    (quadraticLaurentBasisTwo (K := K) n).repr
        (quadraticCoherentInfinityToOverlap (K := K) n y) 1 ∈
      laurentAbove K (-((h n + 1 : ℕ) : ℤ)) := by
  rw [quadraticInfinityImage_laurentCoordinate_one]
  intro z hz
  have hmul := AddMonoidAlgebra.support_coeff_mul_single_subset
    (LaurentPolynomial.invert ((quadraticInfinityBasisTwo (K := K) n).repr y 1).toLaurent)
    (1 : K) (-((h n + 1 : ℕ) : ℤ))
  change z ∈ (LaurentPolynomial.invert ((quadraticInfinityBasisTwo (K := K) n).repr y 1).toLaurent *
    AddMonoidAlgebra.single (-((h n + 1 : ℕ) : ℤ)) (1 : K)).coeff.support at hz
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (hmul hz)
  have hb := quadraticNegativePolynomial_mem_above (K := K) _ ha
  change a ≤ 0 at hb
  change z ≤ -((h n + 1 : ℕ) : ℤ)
  change a + -((h n + 1 : ℕ) : ℤ) = z at he
  omega

end Suzuki
