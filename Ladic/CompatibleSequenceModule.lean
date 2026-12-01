/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AdditiveTorsionTower
public import Mathlib.LinearAlgebra.Pi

/-! Coordinatewise scalar multiplication on the compatible-sequence group.
The transition maps must commute with the specified scalar action. -/

@[expose] public noncomputable section
universe u v w
namespace Ladic

variable (R : Type u) [Semiring R] (A : ℕ → Type v)
  [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
  (d : ∀ n, A (n + 1) →+ A n)
  (hd : ∀ n (c : R) x, d n (c • x) = c • d n x)

def compatibleSequenceSubmodule : Submodule R (∀ n, A n) where
  carrier := {x | ∀ n, d n (x (n + 1)) = x n}
  zero_mem' := (compatibleSequenceSubgroup A d).zero_mem
  add_mem' := (compatibleSequenceSubgroup A d).add_mem
  smul_mem' c x hx n := (hd n c (x (n + 1))).trans (congrArg (c • ·) (hx n))

/-- This uses the original subgroup and its original additive structure. -/
abbrev compatibleSequenceModule : Module R (compatibleSequenceSubgroup A d) :=
  (compatibleSequenceSubmodule R A d hd).module

variable {R A d}

theorem compatibleSequence_smul_coordinate
    (c : R) (x : compatibleSequenceSubgroup A d) (n : ℕ) :
    letI := compatibleSequenceModule R A d hd
    (c • x).val n = c • x.val n := rfl

def compatibleSequenceProjection (n : ℕ) :
    letI := compatibleSequenceModule R A d hd
    compatibleSequenceSubgroup A d →ₗ[R] A n := by
  letI := compatibleSequenceModule R A d hd
  exact
    { toFun := fun x => x.val n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Upgrade a comparison with the inverse limit using its coordinate
formulas. No new additive comparison is chosen. -/
def compatibleSequenceLinearEquiv {M : Type w} [AddCommGroup M] [Module R M]
    (e : M ≃+ compatibleSequenceSubgroup A d)
    (he : ∀ (c : R) x n, (e (c • x)).val n = c • (e x).val n) :
    letI := compatibleSequenceModule R A d hd
    M ≃ₗ[R] compatibleSequenceSubgroup A d := by
  letI := compatibleSequenceModule R A d hd
  exact
    { e with
      map_smul' := fun c x => Subtype.ext (funext (he c x)) }

theorem compatibleSequenceLinearEquiv_apply
    {M : Type w} [AddCommGroup M] [Module R M]
    (e : M ≃+ compatibleSequenceSubgroup A d)
    (he : ∀ (c : R) x n, (e (c • x)).val n = c • (e x).val n)
    (x : M) : compatibleSequenceLinearEquiv hd e he x = e x := rfl

end Ladic
