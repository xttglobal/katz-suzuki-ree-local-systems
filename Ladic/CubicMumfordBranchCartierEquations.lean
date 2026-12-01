/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.PrimeASAlgebra
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Localization.Away.Basic

/-! Cubic divisor ideals (u,y-v), with complementary branch factor
(y-v)^2-1. Their monic generator stays regular over arbitrary
characteristic-three coefficient rings, including nilpotent rings. -/
noncomputable section
namespace Ladic
open Polynomial
open scoped nonZeroDivisors
variable {B : Type*} [CommRing B] [Nontrivial B] [CharP B 3]

def cubicMumfordIdeal (p u v : B[X]) : Ideal (PrimeASAlgebra 3 p) :=
  Ideal.span {algebraMap B[X] (PrimeASAlgebra 3 p) u,
    primeASGenerator 3 p - algebraMap B[X] (PrimeASAlgebra 3 p) v}

theorem cubicMumfordBranch_product (p v : B[X]) :
    (primeASGenerator 3 p - algebraMap B[X] (PrimeASAlgebra 3 p) v) *
      ((primeASGenerator 3 p - algebraMap B[X] (PrimeASAlgebra 3 p) v) ^ 2 - 1) =
    algebraMap B[X] (PrimeASAlgebra 3 p) (p - v ^ 3 + v) := by
  let y := primeASGenerator 3 p
  let t := algebraMap B[X] (PrimeASAlgebra 3 p) v
  have hcube : (y - t) ^ 3 = y ^ 3 - t ^ 3 := sub_pow_char y t
  calc
    _ = (y - t) ^ 3 - (y - t) := by ring
    _ = (y ^ 3 - y) - t ^ 3 + t := by rw [hcube]; ring
    _ = algebraMap B[X] (PrimeASAlgebra 3 p) p - t ^ 3 + t :=
      congrArg (fun a => a - t ^ 3 + t) (primeASGenerator_equation 3 p)
    _ = _ := by rw [map_add, map_sub, map_pow]

theorem cubicMumfordBase_mem_nonZeroDivisors (p u : B[X]) (hu : u.Monic) :
    algebraMap B[X] (PrimeASAlgebra 3 p) u ∈ (PrimeASAlgebra 3 p)⁰ := by
  let b := (primeASPowerBasis 3 p).basis
  apply mem_nonZeroDivisors_iff_left.mpr
  intro f hf
  have hs : u • f = 0 := by simpa only [Algebra.smul_def] using hf
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  have hi := congrArg (fun z : PrimeASAlgebra 3 p => b.repr z i) hs
  have hz : b.repr f i = 0 := hu.mul_right_eq_zero_iff.mp (by simpa using hi)
  simpa only [map_zero, Finsupp.zero_apply] using hz

theorem cubicMumfordIdeal_map_principal {T : Type*} [CommRing T]
    (p u v : B[X]) (hv : u ∣ v ^ 3 - v - p) (φ : PrimeASAlgebra 3 p →+* T)
    (hc : IsUnit (φ ((primeASGenerator 3 p -
      algebraMap B[X] (PrimeASAlgebra 3 p) v) ^ 2 - 1))) :
    Ideal.map φ (cubicMumfordIdeal p u v) =
      Ideal.span {φ (algebraMap B[X] (PrimeASAlgebra 3 p) u)} := by
  obtain ⟨t, ht⟩ := hv
  let J : Ideal T := Ideal.span {φ (algebraMap B[X] (PrimeASAlgebra 3 p) u)}
  have ha : φ (algebraMap B[X] (PrimeASAlgebra 3 p) u) ∈ J :=
    Ideal.subset_span (by simp)
  have he : φ (primeASGenerator 3 p - algebraMap B[X] (PrimeASAlgebra 3 p) v) *
      φ ((primeASGenerator 3 p - algebraMap B[X] (PrimeASAlgebra 3 p) v) ^ 2 - 1) =
      φ (algebraMap B[X] (PrimeASAlgebra 3 p) u) *
        φ (algebraMap B[X] (PrimeASAlgebra 3 p) (-t)) := by
    have hh : p - v ^ 3 + v = u * (-t) := by rw [mul_neg, ← ht]; ring
    rw [← map_mul, cubicMumfordBranch_product, hh, map_mul, map_mul]
  have hb : φ (primeASGenerator 3 p - algebraMap B[X] (PrimeASAlgebra 3 p) v) ∈ J :=
    (J.mul_unit_mem_iff_mem hc).mp (he.symm ▸ J.mul_mem_right _ ha)
  rw [cubicMumfordIdeal, Ideal.map_span, Set.image_pair]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb
  · apply Ideal.span_le.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact Ideal.subset_span (by simp)

theorem cubicMumfordIdeal_map_unit {T : Type*} [CommRing T]
    (p u v : B[X]) (φ : PrimeASAlgebra 3 p →+* T)
    (hb : IsUnit (φ (primeASGenerator 3 p - algebraMap B[X] (PrimeASAlgebra 3 p) v))) :
    Ideal.map φ (cubicMumfordIdeal p u v) = ⊤ := by
  refine Ideal.eq_top_of_isUnit_mem _ ?_ hb
  apply Ideal.mem_map_of_mem
  exact Ideal.subset_span (by simp)

end Ladic
