/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Suzuki.TwoGroupModules
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

/-! **The eigenspace decomposition of a Borel module under the centre.**

The centre `Z ≅ (F_q,+)` of the wild part is elementary abelian, so all its
characters take the values `±1`. This file shows that the characters `λ_c :
b ↦ (-1)^(Tr(cb))`, `c ∈ F_q`, already exhaust them *as far as any module
is concerned*: the operators

  `e_c = q⁻¹ Σ_b λ_c(b) ρ(z_b)`

are projections onto the `λ_c`-eigenspaces and they sum to the identity, so

  `Σ_(c ∈ F_q) dim V_c = dim V`.

No duality theorem for characters is needed; the only input is that the trace
form is nondegenerate, which gives the orthogonality relation
`Σ_c λ_c(b) = 0` for `b ≠ 0`.
-/

namespace Suzuki

open Representation Module Finset

variable {n : ℕ} {E : Type} [Field E] [CharZero E]

omit [CharZero E] in
theorem traceSign_zero : traceSign n E 0 = 1 :=
  traceSign_of_eq_zero absTrace_zero

omit [CharZero E] in
theorem traceSign_one : traceSign n E 1 = -1 :=
  traceSign_of_ne_zero (by rw [absTrace_one]; exact one_ne_zero)

omit [CharZero E] in
theorem traceSign_mul_self (b : SuzukiField n) :
    traceSign n E b * traceSign n E b = 1 := by
  rcases absTrace_eq_zero_or_one (n := n) b with hb | hb
  · rw [traceSign_of_eq_zero hb]; ring
  · rw [traceSign_of_ne_zero (by rw [hb]; exact one_ne_zero)]; ring

/-- **Orthogonality.**  For `b ≠ 0` the character `c ↦ λ_c(b)` is nontrivial,
so it sums to zero. -/
theorem sum_traceSign_eq_zero {b : SuzukiField n} (hb : b ≠ 0) :
    ∑ c : SuzukiField n, traceSign n E (c * b) = 0 := by
  classical
  set S := ∑ c : SuzukiField n, traceSign n E (c * b) with hS
  have hshift : S = ∑ c : SuzukiField n, traceSign n E ((c + b⁻¹) * b) := by
    rw [hS]
    exact (Fintype.sum_equiv (Equiv.addRight b⁻¹) _ _ (fun c => rfl)).symm
  have hval : ∀ c : SuzukiField n,
      traceSign n E ((c + b⁻¹) * b) = - traceSign n E (c * b) := by
    intro c
    have : (c + b⁻¹) * b = c * b + 1 := by
      field_simp
    rw [this, traceSign_add, traceSign_one]
    ring
  rw [Finset.sum_congr rfl (fun c _ => hval c), Finset.sum_neg_distrib, ← hS] at hshift
  have h2 : (2 : E) * S = 0 := by
    rw [two_mul]
    nth_rewrite 2 [hshift]
    ring
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

section Rep

variable {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  (ρ : Representation E (BorelGroup n) V)

/-- The operator by which the central element labelled `b` acts. -/
noncomputable def centreOp (b : SuzukiField n) : V →ₗ[E] V :=
  ρ (borelCentre n (Multiplicative.ofAdd b))

omit [CharZero E] [FiniteDimensional E V] in
theorem centreOp_add (b u : SuzukiField n) :
    centreOp ρ (b + u) = centreOp ρ b * centreOp ρ u := by
  unfold centreOp
  rw [← map_mul, ← map_mul, ← ofAdd_add]

omit [CharZero E] [FiniteDimensional E V] in
theorem centreOp_zero : centreOp ρ 0 = 1 := by
  unfold centreOp
  rw [show (Multiplicative.ofAdd (0 : SuzukiField n)) = 1 from rfl, map_one, map_one]

/-- The projection onto the `λ_c`-eigenspace of the centre. -/
noncomputable def centreProj (c : SuzukiField n) : V →ₗ[E] V :=
  ((q n : E)⁻¹) • ∑ b : SuzukiField n, traceSign n E (c * b) • centreOp ρ b

theorem q_cast_ne_zero' : ((q n : ℕ) : E) ≠ 0 := by
  have hq0 : (0 : ℕ) < q n := lt_trans Nat.zero_lt_one (q_gt_one n)
  exact Nat.cast_ne_zero.mpr hq0.ne'

omit [CharZero E] [FiniteDimensional E V] in
/-- The centre acts on the image of `e_c` through `λ_c`. -/
theorem centreOp_mul_centreProj (c u : SuzukiField n) :
    centreOp ρ u * centreProj ρ c = traceSign n E (c * u) • centreProj ρ c := by
  classical
  unfold centreProj
  rw [Algebra.mul_smul_comm, Finset.mul_sum]
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  have hstep : ∀ b : SuzukiField n,
      centreOp ρ u * (traceSign n E (c * b) • centreOp ρ b)
        = traceSign n E (c * b) • centreOp ρ (u + b) := by
    intro b
    rw [Algebra.mul_smul_comm, centreOp_add]
  rw [Finset.sum_congr rfl (fun b _ => hstep b)]
  refine (Fintype.sum_equiv (Equiv.addLeft u) _ _ ?_).symm
  intro b
  have hb : u + (u + b) = b := by
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  show traceSign n E (c * u) • (traceSign n E (c * b) • centreOp ρ b)
      = traceSign n E (c * (u + b)) • centreOp ρ (u + (u + b))
  rw [hb, smul_smul, mul_add, traceSign_add]

omit [FiniteDimensional E V] in
/-- The projections sum to the identity. -/
theorem sum_centreProj : ∑ c : SuzukiField n, centreProj ρ c = 1 := by
  classical
  unfold centreProj
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ b : SuzukiField n,
      (∑ c : SuzukiField n, traceSign n E (c * b) • centreOp ρ b)
        = (∑ c : SuzukiField n, traceSign n E (c * b)) • centreOp ρ b := by
    intro b
    rw [Finset.sum_smul]
  rw [Finset.sum_congr rfl (fun b _ => hinner b)]
  have hsplit : (∑ b : SuzukiField n,
      (∑ c : SuzukiField n, traceSign n E (c * b)) • centreOp ρ b)
      = ((q n : ℕ) : E) • centreOp ρ 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({0} : Finset (SuzukiField n)))]
    · rw [Finset.sum_singleton]
      congr 1
      have : ∀ c : SuzukiField n, traceSign n E (c * 0) = 1 := by
        intro c; rw [mul_zero]; exact traceSign_zero
      rw [Finset.sum_congr rfl (fun c _ => this c), Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, field_card]
      simp
    · intro b _ hb
      have hb0 : b ≠ 0 := by simpa using hb
      rw [sum_traceSign_eq_zero hb0, zero_smul]
  rw [hsplit, centreOp_zero, smul_smul, inv_mul_cancel₀ q_cast_ne_zero', one_smul]

/-- The `λ_c`-eigenspace of the centre. -/
def centreEigen (c : SuzukiField n) : Submodule E V where
  carrier := {v | ∀ b : SuzukiField n, centreOp ρ b v = traceSign n E (c * b) • v}
  add_mem' := by
    intro u v hu hv b
    rw [map_add, hu b, hv b, smul_add]
  zero_mem' := by intro b; simp
  smul_mem' := by
    intro r v hv b
    rw [map_smul, hv b, smul_comm]

omit [CharZero E] [FiniteDimensional E V] in
theorem mem_centreEigen_iff {c : SuzukiField n} {v : V} :
    v ∈ centreEigen ρ c ↔ ∀ b : SuzukiField n, centreOp ρ b v = traceSign n E (c * b) • v :=
  Iff.rfl

omit [FiniteDimensional E V] in
theorem centreProj_isProj (c : SuzukiField n) :
    LinearMap.IsProj (centreEigen ρ c) (centreProj ρ c) := by
  constructor
  · intro v b
    have := congrArg (fun (f : V →ₗ[E] V) => f v) (centreOp_mul_centreProj ρ c b)
    simpa using this
  · intro v hv
    unfold centreProj
    have hval : ∀ b : SuzukiField n, traceSign n E (c * b) • (centreOp ρ b) v = v := by
      intro b
      rw [hv b, smul_smul, traceSign_mul_self, one_smul]
    simp only [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply]
    rw [Finset.sum_congr rfl (fun b _ => hval b), Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, field_card, ← Nat.cast_smul_eq_nsmul E, smul_smul,
      inv_mul_cancel₀ q_cast_ne_zero', one_smul]

/-- **The eigenspace dimensions add up to the dimension.** -/
theorem sum_finrank_centreEigen :
    ∑ c : SuzukiField n, Module.finrank E (centreEigen ρ c) = Module.finrank E V := by
  classical
  have htr : ∀ c : SuzukiField n,
      LinearMap.trace E V (centreProj ρ c) = (Module.finrank E (centreEigen ρ c) : E) :=
    fun c => (centreProj_isProj ρ c).trace
  have hsum : ∑ c : SuzukiField n, LinearMap.trace E V (centreProj ρ c)
      = LinearMap.trace E V 1 := by
    rw [← map_sum, sum_centreProj]
  rw [Finset.sum_congr rfl (fun c _ => htr c)] at hsum
  have hone : LinearMap.trace E V (1 : V →ₗ[E] V) = (Module.finrank E V : E) := by
    rw [show (1 : V →ₗ[E] V) = LinearMap.id from rfl, LinearMap.trace_id]
  rw [hone] at hsum
  exact_mod_cast hsum

end Rep

end Suzuki
