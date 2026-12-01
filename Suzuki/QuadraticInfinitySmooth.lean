/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.SquareZeroLift
import Suzuki.QuadraticChartPoints
import Mathlib.RingTheory.Smooth.Basic

/-! The infinity chart of the residue curve is smooth over the constant field.
The equation is a hypersurface in the affine plane whose two partial
derivatives generate the unit ideal, so the first-order thickening of its
presentation admits a retraction.
-/

namespace Suzuki

open Polynomial

universe u

variable {K : Type u} [Field K] [CharP K 2]

/-- The presentation of the infinity chart as a quotient of the bivariate
polynomial ring, as a `K`-algebra map. -/
noncomputable def quadraticInfinityPresentation (n : ℕ) :
    K[X][X] →ₐ[K] QuadraticInfinityAlgebra K n :=
  { AdjoinRoot.mk (quadraticInfinityPolynomial (K := K) n) with
    commutes' := fun r => by
      show AdjoinRoot.mk _ (algebraMap K K[X][X] r) =
        algebraMap K (QuadraticInfinityAlgebra K n) r
      rw [AdjoinRoot.algebraMap_eq' (S := K)]
      rfl }

omit [CharP K 2] in
theorem quadraticInfinityPresentation_apply (n : ℕ) (p : K[X][X]) :
    quadraticInfinityPresentation n p = AdjoinRoot.mk (quadraticInfinityPolynomial (K := K) n) p :=
  rfl

omit [CharP K 2] in
theorem quadraticInfinityPresentation_poly (n : ℕ) :
    quadraticInfinityPresentation (K := K) n (quadraticInfinityPolynomial n) = 0 :=
  AdjoinRoot.mk_self

omit [CharP K 2] in
theorem quadraticInfinityPresentation_CX (n : ℕ) :
    quadraticInfinityPresentation (K := K) n (C X) = quadraticInfinityZ n := rfl

omit [CharP K 2] in
theorem quadraticInfinityPresentation_X (n : ℕ) :
    quadraticInfinityPresentation (K := K) n X = quadraticInfinityW n := rfl

theorem quadraticInfinity_formallySmooth (n : ℕ) (hn : 1 ≤ n) :
    Algebra.FormallySmooth K (QuadraticInfinityAlgebra K n) := by
  have hm2 : 2 ≤ h n := by
    have : (2:ℕ) ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    simpa [h] using this
  obtain ⟨m, hm⟩ : ∃ m, h n = m + 1 := ⟨h n - 1, by omega⟩
  set F : K[X][X] := quadraticInfinityPolynomial (K := K) n with hF
  set f : K[X][X] →ₐ[K] QuadraticInfinityAlgebra K n := quadraticInfinityPresentation n with hfdef
  set π : K[X][X] →+* (K[X][X] ⧸ RingHom.ker f.toRingHom ^ 2) :=
    Ideal.Quotient.mk (RingHom.ker f.toRingHom ^ 2) with hπ
  set ζ := π (C X) with hζ
  set ω := π X with hω
  set Φ := π F with hΦdef
  have hfF : f F = 0 := quadraticInfinityPresentation_poly n
  have hfCX : f (C X) = quadraticInfinityZ n := rfl
  have hfX : f X = quadraticInfinityW n := rfl
  have hlift : ∀ p : K[X][X], f.kerSquareLift (π p) = f p := fun _ => rfl
  have hFker : F ∈ RingHom.ker f.toRingHom := RingHom.mem_ker.mpr hfF
  have hΦ2 : Φ ^ 2 = 0 := by
    rw [hΦdef, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hFker 2
  have h2 : (2 : K[X][X] ⧸ RingHom.ker f.toRingHom ^ 2) = 0 := by
    have h0 : (2 : K[X][X]) = 0 := CharTwo.two_eq_zero
    have hc := congrArg π h0
    rwa [map_zero, map_ofNat] at hc
  have hrel0 : ω ^ 2 + ζ ^ (h n + 1) * ω - (ζ + ζ ^ (h n + 1)) = Φ := by
    rw [hΦdef, hF, hζ, hω]
    show _ = π (X ^ 2 + C (X ^ (h n + 1)) * X - C (X + X ^ (h n + 1)))
    rw [map_pow C X (h n + 1),
      show (C (X + X ^ (h n + 1)) : K[X][X]) = (C X : K[X][X]) + (C X : K[X][X]) ^ (h n + 1) by
        rw [map_add, map_pow]]
    simp only [map_sub, map_add, map_mul, map_pow]
  have hrel : ω ^ 2 + ζ ^ (m + 2) * ω - (ζ + ζ ^ (m + 2)) = Φ := by
    rw [show m + 2 = h n + 1 by omega]
    exact hrel0
  have hΦpow : Φ ^ h n = 0 := by
    rw [show h n = 2 + (h n - 2) by omega, pow_add, hΦ2, zero_mul]
  have hfrob0 : (ζ + (ζ ^ h n * (ω + 1) + 1) * Φ) ^ h n = ζ ^ h n := by
    have hadd := add_pow_two_pow_of_two_eq_zero h2 ζ ((ζ ^ h n * (ω + 1) + 1) * Φ) n
    rw [show (2:ℕ) ^ n = h n from rfl] at hadd
    have hz : ((ζ ^ h n * (ω + 1) + 1) * Φ) ^ h n = 0 := by
      have hmp := mul_pow (ζ ^ h n * (ω + 1) + 1) Φ (h n)
      rw [hmp, hΦpow, mul_zero]
    rw [hadd, hz, add_zero]
  have hfrob : (ζ + (ζ ^ (m + 1) * (ω + 1) + 1) * Φ) ^ (m + 1) = ζ ^ (m + 1) := by
    rw [hm.symm]
    exact hfrob0
  have hkey : (ω + ζ ^ m * (ω + 1) ^ 2 * Φ) ^ 2 +
      (ω + ζ ^ m * (ω + 1) ^ 2 * Φ) * (ζ + (ζ ^ (m + 1) * (ω + 1) + 1) * Φ) ^ (h n + 1) =
      (ζ + (ζ ^ (m + 1) * (ω + 1) + 1) * Φ) +
        (ζ + (ζ ^ (m + 1) * (ω + 1) + 1) * Φ) ^ (h n + 1) := by
    have h0 := square_zero_lift_identity m Φ ζ ω h2 hΦ2 hfrob hrel
    rw [show h n + 1 = m + 2 by omega]
    linear_combination h0
  haveI : Algebra.FormallySmooth K K[X][X] :=
    Algebra.FormallySmooth.comp (R := K) (A := K[X]) (B := K[X][X])
  refine Algebra.FormallySmooth.of_split f
    (quadraticInfinityPoint n (ζ + (ζ ^ (m + 1) * (ω + 1) + 1) * Φ)
      (ω + ζ ^ m * (ω + 1) ^ 2 * Φ) hkey) ?_
  refine quadraticInfinity_algHom_ext n ?_ ?_
  · rw [AlgHom.comp_apply, AlgHom.id_apply, quadraticInfinityPoint_Z, hζ, hω, hΦdef]
    simp only [map_add, map_mul, map_pow, map_one, hlift]
    rw [hfF, mul_zero, add_zero, hfCX]
  · rw [AlgHom.comp_apply, AlgHom.id_apply, quadraticInfinityPoint_W, hζ, hω, hΦdef]
    simp only [map_add, map_mul, map_pow, map_one, hlift]
    rw [hfF, mul_zero, add_zero, hfX]

theorem quadraticInfinityAlgebra_smooth (n : ℕ) (hn : 1 ≤ n) :
    Algebra.Smooth K (QuadraticInfinityAlgebra K n) :=
  ⟨quadraticInfinity_formallySmooth n hn, inferInstance⟩

end Suzuki
