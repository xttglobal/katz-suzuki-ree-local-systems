/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Module.NatInt

/-! Finite families of power-torsion elements have a common power
annihilator, with no finite-generation hypothesis. -/
noncomputable section
namespace Ladic
universe u v

theorem finite_power_nsmul_zero_uniform {I : Type u} [Finite I]
    (A : I → Type v) [∀ i, AddCommMonoid (A i)] (p : ℕ) (a : ∀ i, A i)
    (h : ∀ i, ∃ n : ℕ, (p^n) • a i = 0) :
    ∃ n : ℕ, ∀ i, (p^n) • a i = 0 := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  let n : I → ℕ := fun i => (h i).choose
  let N := Finset.univ.sup n
  refine ⟨N, fun i => ?_⟩
  have hi : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
  calc
    (p^N) • a i = (p^(N-n i) * p^(n i)) • a i := by
      rw [← pow_add, Nat.sub_add_cancel hi]
    _ = p^(N-n i) • ((p^(n i)) • a i) := mul_smul _ _ _
    _ = 0 := by rw [(h i).choose_spec, smul_zero]

end Ladic
