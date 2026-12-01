/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticInfinityChart

/-! The origin is the unique prime of the infinity chart above `z=0`.
Its maximal ideal is exactly `(z,w)`, and its residue field is `K`.
-/

namespace Suzuki

open Polynomial

variable {K : Type*} [Field K]

theorem quadraticInfinity_algHom_ext (n : ℕ) {B : Type*} [CommRing B] [Algebra K B]
    {f g : QuadraticInfinityAlgebra K n →ₐ[K] B}
    (hz : f (quadraticInfinityZ n) = g (quadraticInfinityZ n))
    (hw : f (quadraticInfinityW n) = g (quadraticInfinityW n)) : f = g := by
  apply AdjoinRoot.algHom_ext'
  · apply Polynomial.algHom_ext
    exact hz
  · exact hw

theorem quadraticInfinityOrigin_surjective (n : ℕ) :
    Function.Surjective (quadraticInfinityOrigin (K := K) n) := by
  intro a
  exact ⟨algebraMap K (QuadraticInfinityAlgebra K n) a,
    (quadraticInfinityOrigin n).commutes a⟩

noncomputable def quadraticInfinityIdeal (n : ℕ) : Ideal (QuadraticInfinityAlgebra K n) :=
  RingHom.ker (quadraticInfinityOrigin n)

instance quadraticInfinityIdeal_isMaximal (n : ℕ) :
    (quadraticInfinityIdeal (K := K) n).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (quadraticInfinityOrigin_surjective n)

theorem quadraticInfinityIdeal_eq_span (n : ℕ) :
    quadraticInfinityIdeal (K := K) n =
      Ideal.span {quadraticInfinityZ n, quadraticInfinityW n} := by
  let J : Ideal (QuadraticInfinityAlgebra K n) :=
    Ideal.span {quadraticInfinityZ n, quadraticInfinityW n}
  have hz : quadraticInfinityZ (K := K) n ∈ J := Ideal.subset_span (by simp)
  have hw : quadraticInfinityW (K := K) n ∈ J := Ideal.subset_span (by simp)
  have hh : Ideal.Quotient.mkₐ K J =
      (Algebra.ofId K (QuadraticInfinityAlgebra K n ⧸ J)).comp (quadraticInfinityOrigin n) := by
    apply quadraticInfinity_algHom_ext
    · simpa only [Ideal.Quotient.mkₐ_eq_mk, AlgHom.comp_apply,
        quadraticInfinityOrigin_Z, map_zero] using (Ideal.Quotient.eq_zero_iff_mem.mpr hz)
    · simpa only [Ideal.Quotient.mkₐ_eq_mk, AlgHom.comp_apply,
        quadraticInfinityOrigin_W, map_zero] using (Ideal.Quotient.eq_zero_iff_mem.mpr hw)
  apply le_antisymm
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ K J x = 0
    rw [hh, AlgHom.comp_apply]
    have hzero : quadraticInfinityOrigin n x = 0 := hx
    rw [hzero, map_zero]
  · apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact quadraticInfinityOrigin_Z n
    · have hx' : x = quadraticInfinityW n := Set.mem_singleton_iff.mp hx
      subst x
      exact quadraticInfinityOrigin_W n

theorem quadraticInfinity_prime_above_zero (n : ℕ)
    (P : Ideal (QuadraticInfinityAlgebra K n)) [P.IsPrime]
    (hz : quadraticInfinityZ n ∈ P) : P = quadraticInfinityIdeal n := by
  have hw : quadraticInfinityW (K := K) n ∈ P := by
    have hpow : quadraticInfinityW (K := K) n ^ 2 ∈ P := by
      have heq := quadraticInfinity_equation (K := K) n
      rw [← eq_sub_iff_add_eq] at heq
      rw [heq]
      exact P.sub_mem (P.add_mem hz (P.pow_mem_of_mem hz _ (by omega)))
        (P.mul_mem_left _ (P.pow_mem_of_mem hz _ (by omega)))
    exact Ideal.IsPrime.mem_of_pow_mem (inferInstance : P.IsPrime) 2 hpow
  have hle : quadraticInfinityIdeal (K := K) n ≤ P := by
    rw [quadraticInfinityIdeal_eq_span]
    apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hz
    · have hx' : x = quadraticInfinityW n := Set.mem_singleton_iff.mp hx
      subst x
      exact hw
  exact ((quadraticInfinityIdeal_isMaximal n).eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm

noncomputable def quadraticInfinityResidueEquiv (n : ℕ) :
    (QuadraticInfinityAlgebra K n ⧸ quadraticInfinityIdeal n) ≃ₐ[K] K :=
  Ideal.quotientKerAlgEquivOfSurjective (quadraticInfinityOrigin_surjective n)

theorem quadraticInfinityResidueEquiv_mk (n : ℕ) (x : QuadraticInfinityAlgebra K n) :
    quadraticInfinityResidueEquiv n (Ideal.Quotient.mk (quadraticInfinityIdeal n) x) =
      quadraticInfinityOrigin n x :=
  Ideal.quotientKerAlgEquivOfSurjective_mk _ _

end Suzuki
