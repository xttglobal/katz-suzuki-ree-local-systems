/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Ideal.Pure
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section
namespace Ladic
variable (R : Type*) [CommRing R]

/-- If every ideal is pure, every module is flat. Finitely generated
ideals split off from the ring, so tensoring their inclusions is injective. -/
theorem flat_of_pure_ideals (M : Type*) [AddCommGroup M] [Module R M]
    (h : ∀ I : Ideal R, I.Pure) : Module.Flat R M := by
  rw [Module.Flat.iff_rTensor_injective]
  intro I hI
  haveI := h I
  obtain ⟨e, he, hex⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
    I I hI (by
      rw [Ideal.smul_eq_mul]
      exact (Ideal.isIdempotentElem_of_pure I).ge)
  let r : R →ₗ[R] I := LinearMap.toSpanSingleton R I ⟨e, he⟩
  have hr : r.comp I.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (x : R) * e = x
    rw [mul_comm]
    exact hex x x.property
  have ht : (r.rTensor M).comp (I.subtype.rTensor M) = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, hr, LinearMap.rTensor_id]
  exact Function.LeftInverse.injective (fun x => LinearMap.congr_fun ht x)

/-- If every ideal is pure, the ring has no nonzero nilpotents.
This is a consequence used in Stacks 092F. -/
theorem isReduced_of_pure_ideals (h : ∀ I : Ideal R, I.Pure) : IsReduced R := by
  haveI := h (nilradical R)
  constructor
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Ideal.exists_eq_mul_of_pure
    (show x ∈ nilradical R from hx)
  have hu : IsUnit (1 - y) := (show IsNilpotent y from hy).isUnit_one_sub
  apply hu.mul_left_eq_zero.mp
  rw [mul_sub, mul_one, ← hxy, sub_self]

/-- A local ring with pure maximal ideal is a field; no finite-generation
assumption on the ideal is needed. -/
theorem isField_of_pure_maximalIdeal [IsLocalRing R]
    [(IsLocalRing.maximalIdeal R).Pure] : IsField R := by
  apply IsLocalRing.isField_iff_maximalIdeal_eq.mpr
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Ideal.exists_eq_mul_of_pure hx
  have hu : IsUnit (1 - y) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits y hy
  change x = 0
  apply hu.mul_left_eq_zero.mp
  rw [mul_sub, mul_one, ← hxy, sub_self]

end Ladic
