/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NonmonicSimpleRootResidue
import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

namespace Ladic
open Polynomial IsLocalRing

theorem nonmonicSimpleRoot_normalizedUnitLift
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    (f : R[X]) (hc : f.coeff 0 ≠ 0)
    (hm : f.coeff 0 ∈ maximalIdeal R) (ha : IsUnit (f.coeff 1)) :
    ∃ y : R, f.reverse.integralNormalization.IsRoot y ∧ IsUnit y := by
  have ha0 : f.coeff 1 ≠ 0 := ha.ne_zero
  have hN : 1 ≤ f.natDegree := le_natDegree_of_ne_zero ha0
  let φ := residue R
  let a := φ (f.coeff 1)
  have ha' : a ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr ha
  have hc' : φ (f.coeff 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have hp := nonmonicSimpleRoot_residuePolynomial f φ hc hN hc'
  have hfac : X ^ f.natDegree + C a * X ^ (f.natDegree - 1) =
      (X ^ (f.natDegree - 1) : (ResidueField R)[X]) * (X + C a) := by
    rw [mul_add, ← pow_succ]
    have hn : f.natDegree - 1 + 1 = f.natDegree := by omega
    rw [hn]; ring
  have hroot : f.reverse.integralNormalization.eval₂ φ (-a) = 0 := by
    rw [eval₂_eq_eval_map, hp, hfac]
    simp
  have hder : f.reverse.integralNormalization.derivative.eval₂ φ (-a) ≠ 0 := by
    rw [eval₂_eq_eval_map, ← derivative_map, hp, hfac, derivative_mul]
    simpa using pow_ne_zero (f.natDegree - 1) (neg_ne_zero.mpr ha')
  have hf : f.reverse ≠ 0 := by
    intro h; have hz : f = 0 := reverse_eq_zero.mp h; simp [hz] at hc
  obtain ⟨y, hy, he⟩ :=
    ((HenselianLocalRing.TFAE R).out 0 2 rfl rfl).mp (inferInstance : HenselianLocalRing R)
      φ Ideal.Quotient.mk_surjective f.reverse.integralNormalization
      (monic_integralNormalization hf) (-a) hroot hder
  refine ⟨y, hy, (residue_ne_zero_iff_isUnit y).mp ?_⟩
  rw [he]
  exact neg_ne_zero.mpr ha'

end Ladic
