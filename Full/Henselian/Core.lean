/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Lifting algebra maps out of finite étale algebras along a Henselian-type reduction

Let `B` be a ring, `I ≤ jacobson ⊥` an ideal, `C` a finite étale `B`-algebra and `E` a finite
`B`-algebra, with `J = I E`.

This file holds the inputs: `Katz.Henselian.IdempotentsLift` with
`idempotentsLift_of_henselianRing` (over a Henselian pair, idempotents lift), and
`isUnit_one_add_of_mem_map` (`1 + z` is a unit for `z ∈ J`, by Nakayama). The results are in
`Full/Henselian/Lift.lean`:

* `Katz.Henselian.algHom_eq_of_quotient` : two `B`-algebra maps `C → E` that agree modulo `J`
  are equal (only `I ≤ jacobson ⊥` and `C` formally unramified of essentially finite type).
* `Katz.Henselian.exists_algHom_lift` : if idempotents of `E ⊗[B] C` lift modulo `I`, every
  `B`-algebra map `C → E ⧸ J` lifts to `C → E`.
-/

open TensorProduct

namespace Katz.Henselian

/-- Idempotents of `F ⧸ J` lift to idempotents of `F`. -/
def IdempotentsLift (F : Type*) [CommRing F] (J : Ideal F) : Prop :=
  ∀ e : F, e * e - e ∈ J → ∃ ε : F, IsIdempotentElem ε ∧ ε - e ∈ J

/-- Over a Henselian pair (Mathlib's definition), idempotents lift: they are the simple roots
of `X ^ 2 - X`. -/
theorem idempotentsLift_of_henselianRing {F : Type*} [CommRing F] (J : Ideal F)
    [HenselianRing F J] : IdempotentsLift F J := by
  open Polynomial in
  intro e he
  have monic : (X ^ 2 - X : F[X]).Monic := by
    have : (X ^ 2 - X : F[X]) = X * (X - C 1) := by rw [C_1]; ring
    rw [this]
    exact monic_X.mul (monic_X_sub_C 1)
  obtain ⟨a, ha, hae⟩ := HenselianRing.is_henselian (X ^ 2 - X : F[X]) monic e
    (by simpa [sq] using he) (by
      have hd : (derivative (X ^ 2 - X : F[X])).eval e = 2 * e - 1 := by
        simp; ring
      rw [hd]
      have : (Ideal.Quotient.mk J (2 * e - 1)) * Ideal.Quotient.mk J (2 * e - 1) = 1 := by
        rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
        have : (2 * e - 1) * (2 * e - 1) - 1 = 4 * (e * e - e) := by ring
        rw [this]
        exact J.mul_mem_left _ he
      exact isUnit_iff_exists_inv.mpr ⟨_, this⟩)
  refine ⟨a, ?_, hae⟩
  have : a ^ 2 - a = 0 := by simpa [IsRoot] using ha
  unfold IsIdempotentElem
  rw [← sub_eq_zero, ← this, sq]

section Unit

variable {B E : Type*} [CommRing B] [CommRing E] [Algebra B E] [Module.Finite B E]

/-- If `I ≤ jacobson ⊥` and `E` is finite over `B`, then `I E ≤ jacobson ⊥`, in the form:
`1 + z` is a unit for `z ∈ I E` (Nakayama). -/
theorem isUnit_one_add_of_mem_map {I : Ideal B} (hI : I ≤ Ideal.jacobson ⊥) {z : E}
    (hz : z ∈ I.map (algebraMap B E)) : IsUnit (1 + z) := by
  let f : E →ₗ[B] E := LinearMap.mulLeft B (1 + z)
  have htop : (⊤ : Submodule B E) ≤ LinearMap.range f := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top) hI
    intro x _
    have hx : x = f x - z * x := by simp [f]; ring
    rw [hx]
    apply Submodule.sub_mem _ (Submodule.mem_sup_left (LinearMap.mem_range.mpr ⟨x, rfl⟩))
    apply Submodule.mem_sup_right
    rw [Ideal.smul_top_eq_map]
    exact (I.map (algebraMap B E)).mul_mem_right x hz
  obtain ⟨y, hy⟩ := htop (Submodule.mem_top : (1 : E) ∈ ⊤)
  exact isUnit_iff_exists_inv.mpr ⟨y, by simpa [f] using hy⟩

theorem isUnit_of_sub_one_mem_map {I : Ideal B} (hI : I ≤ Ideal.jacobson ⊥) {u : E}
    (hu : u - 1 ∈ I.map (algebraMap B E)) : IsUnit u := by
  simpa using isUnit_one_add_of_mem_map hI hu

end Unit

end Katz.Henselian
