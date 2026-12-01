/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalFiberPolynomial

/-! The local differential exponent is at least e-1, and is at least e
when the characteristic divides e. Together with the tame formula this
gives the exact criterion for equality in the ramification bound. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]

theorem wronskian_rootMultiplicity_lower (Q U : K[X]) (c : K)
    (hu : U ≠ 0) (hc : U.eval c = 0) (hw : wronskian Q U ≠ 0) :
    U.rootMultiplicity c - 1 ≤ (wronskian Q U).rootMultiplicity c := by
  obtain ⟨H, hU, _⟩ := U.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hu c
  have hm : U.rootMultiplicity c - 1 + 1 = U.rootMultiplicity c :=
    Nat.sub_add_cancel ((rootMultiplicity_pos hu).mpr hc)
  apply (le_rootMultiplicity_iff hw).mpr
  refine ⟨C (U.rootMultiplicity c : K) * Q * H + (X - C c) * wronskian Q H, ?_⟩
  conv_lhs => rw [hU, ← hm, wronskian_parameter_pow]
  rw [hm]

theorem wronskian_rootMultiplicity_wild (Q U : K[X]) (c : K)
    (hu : U ≠ 0) (hc : U.eval c = 0) (hw : wronskian Q U ≠ 0)
    (he : (U.rootMultiplicity c : K) = 0) :
    U.rootMultiplicity c ≤ (wronskian Q U).rootMultiplicity c := by
  obtain ⟨H, hU, _⟩ := U.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hu c
  have hm : U.rootMultiplicity c - 1 + 1 = U.rootMultiplicity c :=
    Nat.sub_add_cancel ((rootMultiplicity_pos hu).mpr hc)
  apply (le_rootMultiplicity_iff hw).mpr
  refine ⟨wronskian Q H, ?_⟩
  conv_lhs => rw [hU, ← hm, wronskian_parameter_pow]
  rw [hm, he, map_zero, zero_mul, zero_mul, zero_add, ← mul_assoc, ← pow_succ, hm]

theorem rationalFiberPolynomial_order_lower (P Q : K[X]) (c : K)
    (hq : Q.eval c ≠ 0) (hw : wronskian Q P ≠ 0) :
    (rationalFiberPolynomial P Q c).rootMultiplicity c - 1 ≤ (wronskian Q P).rootMultiplicity c := by
  have hU := rationalFiberPolynomial_ne_zero P Q c hw
  have hW : wronskian Q (rationalFiberPolynomial P Q c) ≠ 0 := by
    rwa [rationalFiberPolynomial_wronskian]
  have h := wronskian_rootMultiplicity_lower Q _ c hU (rationalFiberPolynomial_eval P Q c hq) hW
  rwa [rationalFiberPolynomial_wronskian] at h

theorem rationalFiberPolynomial_wild_order (P Q : K[X]) (c : K)
    (hq : Q.eval c ≠ 0) (hw : wronskian Q P ≠ 0)
    (he : ((rationalFiberPolynomial P Q c).rootMultiplicity c : K) = 0) :
    (rationalFiberPolynomial P Q c).rootMultiplicity c ≤ (wronskian Q P).rootMultiplicity c := by
  have hU := rationalFiberPolynomial_ne_zero P Q c hw
  have hW : wronskian Q (rationalFiberPolynomial P Q c) ≠ 0 := by
    rwa [rationalFiberPolynomial_wronskian]
  have h := wronskian_rootMultiplicity_wild Q _ c hU (rationalFiberPolynomial_eval P Q c hq) hW he
  rwa [rationalFiberPolynomial_wronskian] at h

end Ladic
