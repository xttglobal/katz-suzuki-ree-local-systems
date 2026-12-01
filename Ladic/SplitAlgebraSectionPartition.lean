/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public noncomputable section
open scoped BigOperators
namespace Ladic

/-- A section obtained from a split finite algebra is constant on the
orthogonal idempotent pieces specified by its algebra map. The construction
does not require the target algebra to be a domain or reduced. -/
theorem splitAlgebraSection_idempotent_partition
    {K A S I : Type*} [CommRing K] [CommRing A] [CommRing S]
    [Algebra K A] [Algebra K S] [Fintype I]
    (e : A ≃ₐ[K] (I → K)) (f : A →ₐ[K] S) (t : A) :
    ∃ d : I → S, (∑ i, d i) = 1 ∧
      (∀ i, d i * d i = d i) ∧
      (∀ i, d i * f t = d i * algebraMap K S (e t i)) := by
  classical
  let d : I → S := fun i => f (e.symm (Pi.single i 1))
  refine ⟨d, ?_, ?_, ?_⟩
  · have hsum : (∑ i : I, Pi.single i (1 : K)) = 1 := by
      ext i
      simp
    change (∑ i, f (e.symm (Pi.single i 1))) = 1
    rw [← map_sum, ← map_sum, hsum, map_one, map_one]
  · intro i
    have hi : (Pi.single i (1 : K) : I → K) * Pi.single i 1 = Pi.single i 1 := by
      ext j
      by_cases h : i = j
      · subst j
        simp
      · simp [Pi.single_apply, h]
    change f (e.symm (Pi.single i 1)) * f (e.symm (Pi.single i 1)) = _
    rw [← map_mul, ← map_mul, hi]
  · intro i
    have hi : Pi.single i (1 : K) * e t =
        Pi.single i 1 * algebraMap K (I → K) (e t i) := by
      ext j
      by_cases h : i = j
      · subst j
        simp
      · simp [Pi.single_apply, h]
    have h := congrArg (fun z => f (e.symm z)) hi
    simpa only [map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.commutes,
      AlgHom.commutes] using h

end Ladic
