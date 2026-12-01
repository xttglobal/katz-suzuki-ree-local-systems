/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymFrobenius
import Ladic.FiniteTernaryArtinSchreierTraceFibers

/-! Rational points on the two affine Artin–Schreier equations. The
formula applies over every finite extension of the defining field. -/
noncomputable section
namespace Ree.DefiningField
open Finset Module
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
  [CharP K 3] [Algebra (ZMod 3) K] [FiniteDimensional (ZMod 3) K]

/-- A rational point, with the abscissa followed by a root in its fiber. -/
abbrev ASPoints (f : K → K) := (x : K) × {y : K // y^3-y=f x}

omit [CharP K 3] [FiniteDimensional (ZMod 3) K] in
private theorem fiber_characters (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0) (z : K) :
    (Fintype.card {y : K // y^3-y=z} : ℂ) = 1 + lifted φ z + lifted φ (-z) := by
  classical
  have hc : Fintype.card {y : K // y^3-y=z} =
      if Algebra.trace (ZMod 3) K z = 0 then 3 else 0 := by
    have h := Ladic.finiteTernaryAS_fiber_card K z
    simp only [← Nat.card_eq_fintype_card] at h ⊢
    exact h
  rw [hc]
  let i := Algebra.trace (ZMod 3) K z
  change _ = 1 + φ i + φ (Algebra.trace (ZMod 3) K (-z))
  rw [map_neg]
  change ((if i=0 then 3 else 0 : ℕ) : ℂ) = 1 + φ i + φ (-i)
  have sum := AddChar.sum_eq_zero_iff_ne_zero.mpr hp
  change (∑ j : Fin 3, φ j) = 0 at sum
  rw [Fin.sum_univ_three] at sum
  change φ 0 + φ 1 + φ (-1) = 0 at sum
  rw [φ.map_zero_eq_one] at sum
  have cases := (show ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = -1 by decide) i
  rcases cases with h | h | h
  · norm_num [h]
  · rw [h]; norm_num; exact sum.symm
  · rw [h]; norm_num; linear_combination -sum

omit [FiniteDimensional (ZMod 3) K] in
/-- The point-count difference equals the sum of the two cubic Fourier sums,
including when the Fourier parameter vanishes. -/
theorem prym_affine_point_difference (n : ℕ) (φ : AddChar (ZMod 3) ℂ)
    (hp : φ ≠ 0) (t : K) :
    let f := fun z : K => (katzPoly (k := K) n).eval z + t*z
    (Fintype.card (ASPoints (fun x => f (x^2))) : ℂ) - Fintype.card (ASPoints f) =
      katzSum n (lifted φ) t + katzSum n (lifted (-φ)) t := by
  classical
  intro f
  let a := fun z : K => (Fintype.card {y : K // y^3-y=f z} : ℂ)
  have hc : ringChar K ≠ 2 := by rw [ringChar.eq K 3]; decide
  have sq (z : K) : ((univ.filter (fun y : K => y^2=z)).card : ℂ) = chi K z + 1 := by
    have h := quadraticChar_card_sqrts hc z
    change _ = ((quadraticChar K z : ℤ) : ℂ) + 1
    simp only [Set.toFinset_setOf] at h
    exact_mod_cast h
  have weighted : (∑ x : K, a (x^2)) = ∑ z : K, (chi K z + 1) * a z := by
    calc
      _ = ∑ z : K, ∑ x ∈ univ.filter (fun x : K => x^2=z), a (x^2) :=
        (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
      _ = _ := by
        apply sum_congr rfl
        intro z _
        rw [← sq, ← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun x hx => congrArg a (mem_filter.mp hx).2
  have cancel : (∑ z : K, chi K z) = 0 := by
    change (∑ z : K, ((quadraticChar K z : ℤ) : ℂ)) = 0
    exact_mod_cast quadraticChar_sum_zero hc
  have opposite (z : K) : lifted (-φ) z = lifted φ (-z) := by
    change (-φ) (Algebra.trace (ZMod 3) K z) = φ (Algebra.trace (ZMod 3) K (-z))
    rw [map_neg, AddChar.neg_apply]
  change (Fintype.card ((x : K) × {y : K // y^3-y=f (x^2)}) : ℂ) -
    Fintype.card ((x : K) × {y : K // y^3-y=f x}) = _
  simp only [Fintype.card_sigma, Nat.cast_sum]
  change (∑ x : K, a (x^2)) - ∑ x : K, a x = _
  rw [weighted]
  simp only [add_mul, one_mul, sum_add_distrib, add_sub_cancel_right]
  change (∑ x : K, chi K x * a x) = (∑ x : K, chi K x * lifted φ (f x)) +
    ∑ x : K, chi K x * lifted (-φ) (f x)
  simp_rw [show ∀ x, a x = 1 + lifted φ (f x) + lifted φ (-(f x)) from
    fun x => fiber_characters φ hp (f x), opposite, mul_add, mul_one]
  rw [sum_add_distrib, sum_add_distrib, cancel, zero_add]

/-- Katz's normalization over an arbitrary finite extension uses the
absolute field degree in the exponent. -/
def extensionTrace (n : ℕ) (φ : AddChar (ZMod 3) ℂ) (t : K) : ℂ :=
  -katzSum n (lifted φ) t / beta φ ^ finrank (ZMod 3) K

omit [CharP K 3] [FiniteDimensional (ZMod 3) K] in
private theorem recover (n m : ℕ) (t : K)
    (degree : finrank (ZMod 3) K = ((2*n+1)*m)*(4*Monoid.exponent (ReeMatrixGroup n)))
    (ψ : AddChar (ZMod 3) ℂ) (nonzero : ψ ≠ 0)
      {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (T : End ℂ U) (traceT : extensionTrace n ψ t = LinearMap.trace ℂ U (T^(4*Monoid.exponent (ReeMatrixGroup n)))) :
      -katzSum n (lifted ψ) t =
        LinearMap.trace ℂ U ((beta ψ ^ ((2*n+1)*m) • T)^(4*Monoid.exponent (ReeMatrixGroup n))) := by
    have b : beta ψ ≠ 0 := by
      intro hb
      have hs := beta_sq ψ nonzero
      rw [hb] at hs
      norm_num at hs
    have v := (div_eq_iff (pow_ne_zero _ b)).mp traceT
    rw [smul_pow, map_smul, smul_eq_mul, ← pow_mul]
    rw [degree] at v
    simpa only [mul_comm (LinearMap.trace _ _ _)] using v

/-- Apply the normalized trace formula on both primitive characters. Its
geometric inputs are the two Frobenius trace identifications for the Katz
representations. All point counts and powers are then computed in Lean. -/
theorem prym_point_count_after_extension (n m : ℕ) (φ : AddChar (ZMod 3) ℂ)
    (hp : φ ≠ 0) (t : K)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : ReeMatrixGroup n →* End ℂ V) (σ : ReeMatrixGroup n →* End ℂ W)
    (g h : ReeMatrixGroup n) (rv : finrank ℂ V = D n) (rw' : finrank ℂ W = D n)
    (degree : finrank (ZMod 3) K = ((2*n+1)*m)*(4*Monoid.exponent (ReeMatrixGroup n)))
    (trace₁ : extensionTrace n φ t =
      LinearMap.trace ℂ V ((ρ g)^(4*Monoid.exponent (ReeMatrixGroup n))))
    (trace₂ : extensionTrace n (-φ) t =
      LinearMap.trace ℂ W ((σ h)^(4*Monoid.exponent (ReeMatrixGroup n)))) :
    let M := Monoid.exponent (ReeMatrixGroup n)
    let f := fun z : K => (katzPoly (k := K) n).eval z + t*z
    (Fintype.card (ASPoints (fun x => f (x^2))) : ℂ) - Fintype.card (ASPoints f) =
      -2 * (D n : ℂ) * (q n : ℂ) ^ (2*m*M) := by
  dsimp only
  rw [prym_affine_point_difference n φ hp]
  have s := prym_trace_after_extension n m φ (-φ) hp (neg_ne_zero.mpr hp) ρ σ g h rv rw'
  dsimp only at s
  rw [← recover n m t degree φ hp (ρ g) trace₁, ← recover n m t degree (-φ) (neg_ne_zero.mpr hp) (σ h) trace₂] at s
  linear_combination s

end Ree.DefiningField
