/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.FieldTheory.RatFunc.Basic

/-! Normalized numerator and denominator descend coefficientwise under a
constant-field automorphism. This is the field descent step after a
normalized invariant has been proved to generate the geometric quotient. -/
noncomputable section
namespace Ladic
open Polynomial
set_option autoImplicit false
variable {K L : Type*} [Field K] [Field L]

private theorem reducedMonicFraction_unique
    (p q p' q' : K[X]) (hq : q.Monic) (hq' : q'.Monic)
    (hc : IsCoprime p q) (hc' : IsCoprime p' q')
    (h : p * q' = p' * q) : p = p' ∧ q = q' := by
  have hdiv : q ∣ q' := hc.symm.dvd_of_dvd_mul_left
    (h.symm ▸ dvd_mul_left q p')
  have hdiv' : q' ∣ q := hc'.symm.dvd_of_dvd_mul_left
    (h ▸ dvd_mul_left q' p)
  have he : q = q' := Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff
    hdiv (Polynomial.natDegree_le_of_dvd hdiv' hq.ne_zero)
    (hq.leadingCoeff.trans hq'.leadingCoeff.symm)
  constructor
  · apply mul_right_cancel₀ hq.ne_zero
    simpa only [he] using h
  · exact he

def rationalCoefficientMap (f : K →+* L) : RatFunc K →+* RatFunc L :=
  RatFunc.mapRingHom (Polynomial.mapRingHom f)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
      (Polynomial.mapRingHom f) (Polynomial.map_injective f f.injective))

theorem rationalCoefficientMap_fraction (f : K →+* L) (p q : K[X]) :
    rationalCoefficientMap f
      (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap L[X] (RatFunc L) (p.map f) /
        algebraMap L[X] (RatFunc L) (q.map f) := by
  exact RatFunc.map_apply_div (Polynomial.mapRingHom f)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
      (Polynomial.mapRingHom f) (Polynomial.map_injective f f.injective)) p q

theorem rationalCoefficientMap_normalized (f : K →+* L) (x : RatFunc K) :
    (rationalCoefficientMap f x).num = x.num.map f ∧
      (rationalCoefficientMap f x).denom = x.denom.map f := by
  have hx : rationalCoefficientMap f x =
      algebraMap L[X] (RatFunc L) (x.num.map f) /
        algebraMap L[X] (RatFunc L) (x.denom.map f) := by
    conv_lhs => rw [← RatFunc.num_div_denom x]
    exact rationalCoefficientMap_fraction f x.num x.denom
  have hcross := (RatFunc.num_mul_eq_mul_denom_iff
    ((RatFunc.monic_denom x).map f).ne_zero).mpr hx
  exact reducedMonicFraction_unique _ _ _ _
    (RatFunc.monic_denom _) ((RatFunc.monic_denom x).map f)
    (RatFunc.isCoprime_num_denom _)
    ((RatFunc.isCoprime_num_denom x).map (Polynomial.mapRingHom f)) hcross

theorem rationalCoefficientFixed_coefficients (a : K ≃+* K)
    (x : RatFunc K) (hx : rationalCoefficientMap a.toRingHom x = x) :
    (∀ i, a (x.num.coeff i) = x.num.coeff i) ∧
      (∀ i, a (x.denom.coeff i) = x.denom.coeff i) := by
  have hn := rationalCoefficientMap_normalized a.toRingHom x
  rw [hx] at hn
  constructor
  · intro i
    change a.toRingHom (x.num.coeff i) = x.num.coeff i
    simpa only [Polynomial.coeff_map]
      using (congrArg (fun p : K[X] => p.coeff i) hn.1).symm
  · intro i
    change a.toRingHom (x.denom.coeff i) = x.denom.coeff i
    simpa only [Polynomial.coeff_map]
      using (congrArg (fun p : K[X] => p.coeff i) hn.2).symm

end Ladic
