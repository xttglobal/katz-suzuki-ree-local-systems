/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BorelGroup
public import Ree.CharThree
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

@[expose] public noncomputable section

/-! # The corrected chart character

For the chart whose centre is labelled `R`, the `Q`-character above the
central character `λ` is `(B, C) ↦ ψ Tr(λ C)`; for the chart labelled `R + A₀`
the scalar primitive uses `V_{A₀} = V + 2 A₀^h U + A₀^(2h) R`, so its
`Q`-character is

    (B, C) ↦ ψ Tr( λ (C + 2 A₀^h B) ).

This formula, and the fact that it gives a free orbit of `q` characters of `Q`
above each nonzero `λ`, are proved here (see Supplement D, §4).

`chartForm n A₀` is the linear form `C + 2 A₀^h B` itself; `chartChar ψ n lam A₀`
is the character `ψ (λ · chartForm)`, with `ψ` standing for `ψ ∘ Tr_(F_q/F_3)`,
which is an additive character of `F_q`.  Proved:

* `chartForm_conj`: the translated chart's form is the base chart's form composed
  with conjugation by the wild translation `(A₀, 0, 0)` — so the family is one
  conjugation orbit, not an unrelated list;
* `chartChar` is a character of `Q` (`map_mul'` uses only that `Q` is abelian in
  the `B`- and `C`-coordinates);
* `chartOrbit_bijective`: over a finite field, `A₀ ↦ 2 λ A₀^h` is a bijection for
  `λ ≠ 0`, so the orbit is **free and transitive** and has exactly `q` members;
* `chartChar_injective`: the `q` characters are pairwise distinct, for any
  additive character that separates points in the sense of `hsep` — the property
  of `ψ ∘ Tr` for a nontrivial `ψ`.
-/

namespace Ree

open ThreeGroup

variable {k : Type*} [CommRing k] [CharP k 3] {n : ℕ}

/-- The linear form trivializing the chart labelled `R + A₀`:
`(B, C) ↦ C + 2 A₀^h B`. -/
def chartForm (n : ℕ) (A₀ : k) (x : ThreeGroup n k) : k := x.C + 2 * A₀ ^ h n * x.B

@[simp] theorem chartForm_zero (x : ThreeGroup n k) : chartForm n (0 : k) x = x.C := by
  simp [chartForm]

/-- **The chart family is one conjugation orbit.** The form of the chart labelled
`R + A₀` is the base chart's form, composed with conjugation by the wild
translation `(A₀, 0, 0)`. [the paper, §1; Supplement D, §4] -/
theorem chartForm_conj (A₀ : k) {x : ThreeGroup n k} (hx : x.A = 0) :
    chartForm n (0 : k)
        ((⟨A₀, 0, 0⟩ : ThreeGroup n k) * x * (⟨A₀, 0, 0⟩ : ThreeGroup n k)⁻¹)
      = chartForm n A₀ x := by
  rw [conj_of_mem_Qsub _ hx]
  simp [chartForm]

/-- The form is additive on `Q`. -/
theorem chartForm_mul (A₀ : k) {x y : ThreeGroup n k} (hx : x.A = 0) (hy : y.A = 0) :
    chartForm n A₀ (x * y) = chartForm n A₀ x + chartForm n A₀ y := by
  simp only [chartForm, mul_B, mul_C, hx, hy, zero_pow_h, zero_pow_two_h,
    mul_zero, zero_mul, add_zero]
  ring

section Character

variable {E : Type*} [CommMonoid E]

/-- **The corrected chart character**: `(B, C) ↦ ψ(λ (C + 2 A₀^h B))`,
as a character of `Q`. -/
def chartChar (ψ : AddChar k E) (n : ℕ) (lam A₀ : k) : Qsub n k →* E where
  toFun x := ψ (lam * chartForm n A₀ (x : ThreeGroup n k))
  map_one' := by
    simp only [chartForm, OneMemClass.coe_one, one_B, one_C, mul_zero, add_zero,
      zero_add]
    simpa using ψ.map_zero_eq_one
  map_mul' x y := by
    have hx : ((x : ThreeGroup n k)).A = 0 := mem_Qsub.mp x.2
    have hy : ((y : ThreeGroup n k)).A = 0 := mem_Qsub.mp y.2
    show ψ (lam * chartForm n A₀ ((x : ThreeGroup n k) * (y : ThreeGroup n k))) = _
    rw [chartForm_mul A₀ hx hy, mul_add, ψ.map_add_eq_mul]

theorem chartChar_apply (ψ : AddChar k E) (lam A₀ : k) (x : Qsub n k) :
    chartChar ψ n lam A₀ x
      = ψ (lam * ((x : ThreeGroup n k).C + 2 * A₀ ^ h n * (x : ThreeGroup n k).B)) := rfl

end Character

section Orbit

variable {k : Type*} [Field k] [Finite k] [CharP k 3] {n : ℕ}

/-- The `h`-th power map is a bijection of a finite field of characteristic
three. -/
theorem powH_bijective (n : ℕ) : Function.Bijective (fun x : k => x ^ h n) := by
  have hinj : Function.Injective (fun x : k => x ^ h n) := fun x y hxy =>
    (iterateFrobenius k 3 n).injective hxy
  exact Finite.injective_iff_bijective.mp hinj

/-- **The `q` chart characters above a nonzero `λ` form a free orbit.** The
`B`-part of the chart form is `2 λ A₀^h`, and `A₀ ↦ 2 λ A₀^h` is a bijection of
the field. [the paper, §1; Supplement D, §4] -/
theorem chartOrbit_bijective {lam : k} (hlam : lam ≠ 0) :
    Function.Bijective (fun A₀ : k => 2 * lam * A₀ ^ h n) := by
  have h2 : (2 : k) ≠ 0 := by
    rw [two_eq_neg_one]
    exact neg_ne_zero.mpr one_ne_zero
  have hmul : Function.Bijective (fun x : k => 2 * lam * x) :=
    (Equiv.mulLeft₀ (2 * lam) (mul_ne_zero h2 hlam)).bijective
  exact hmul.comp (powH_bijective n)

/-- **The `q` chart characters above a nonzero `λ` are pairwise distinct.**  The
hypothesis `hsep` is that `ψ` separates points — the standard property of
`ψ ∘ Tr_(F_q/F_3)` for a nontrivial additive character `ψ` of `F_3`. -/
theorem chartChar_injective {E : Type*} [CommGroup E] {ψ : AddChar k E}
    (hsep : ∀ u : k, u ≠ 0 → ∃ b : k, ψ (u * b) ≠ 1)
    {lam : k} (hlam : lam ≠ 0) :
    Function.Injective (fun A₀ : k => chartChar ψ n lam A₀) := by
  intro A₀ A₁ hEq
  by_contra hne
  have hu : 2 * lam * A₀ ^ h n - 2 * lam * A₁ ^ h n ≠ 0 := by
    intro hcon
    exact hne ((chartOrbit_bijective (n := n) hlam).injective (by linear_combination hcon))
  obtain ⟨b, hb⟩ := hsep _ hu
  refine hb ?_
  have hmem : (⟨0, b, 0⟩ : ThreeGroup n k) ∈ Qsub n k := mem_Qsub.mpr rfl
  have h0 := DFunLike.congr_fun hEq (⟨⟨0, b, 0⟩, hmem⟩ : Qsub n k)
  simp only [chartChar_apply] at h0
  have : ψ ((2 * lam * A₀ ^ h n - 2 * lam * A₁ ^ h n) * b)
      = ψ (lam * (0 + 2 * A₀ ^ h n * b)) / ψ (lam * (0 + 2 * A₁ ^ h n * b)) := by
    rw [← ψ.map_sub_eq_div]
    ring_nf
  rw [this, h0, div_self']

end Orbit

section ReeFieldFrobenius

/-- **The `h`-th power map is not the identity on the Ree field**, because
`h = 3^n < q = 3^(2n+1)`: a generator of `F_q^*` would otherwise have order
dividing `h - 1`.  This discharges the hypothesis of
`ThreeGroup.mem_center_iff` over the Ree field. -/
theorem exists_pow_h_ne {n : ℕ} (hn : 1 ≤ n) : ∃ t : ReeField n, t ^ h n ≠ t := by
  classical
  letI := Fintype.ofFinite (ReeField n)
  by_contra hcon
  push_neg at hcon
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ReeField n)ˣ)
  have hgx : ((g : ReeField n)) ^ h n = (g : ReeField n) := hcon _
  have hgu : g ^ h n = g := Units.ext (by push_cast; exact hgx)
  have hh1 : h n - 1 + 1 = h n := by have := h_pos n; omega
  have h1 : g ^ (h n - 1) = 1 := by
    have hstep : g ^ (h n - 1) * g = 1 * g := by
      rw [one_mul, ← pow_succ, hh1]; exact hgu
    exact mul_right_cancel hstep
  have hord : orderOf g ∣ h n - 1 := orderOf_dvd_of_pow_eq_one h1
  have hcard : orderOf g = Nat.card (ReeField n)ˣ :=
    orderOf_eq_card_of_forall_mem_zpowers hg
  have hunits : Nat.card (ReeField n)ˣ = q n - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, Fintype.card_eq_nat_card,
      reeField_card]
  have hle : q n - 1 ≤ h n - 1 := by
    refine Nat.le_of_dvd ?_ (by rw [← hunits, ← hcard]; exact hord)
    have := h_ge_three hn
    omega
  have h3 := h_ge_three hn
  have hq := q_eq n
  have hlt : h n < q n := by nlinarith [h3, hq]
  omega

/-- The centre of the Ree wild group over the Ree field is exactly
`Z = {(0, 0, C)}`, unconditionally for `n ≥ 1`. -/
theorem mem_center_reeField_iff {n : ℕ} (hn : 1 ≤ n) (x : ThreeGroup n (ReeField n)) :
    x ∈ Subgroup.center (ThreeGroup n (ReeField n)) ↔ x.A = 0 ∧ x.B = 0 :=
  ThreeGroup.mem_center_iff (exists_pow_h_ne hn) x

end ReeFieldFrobenius

end Ree
