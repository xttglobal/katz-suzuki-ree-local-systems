/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Suzuki.TwoGroupHeisenberg
public import Suzuki.BorelCharacterTheory

@[expose] public section

/-! **The simple modules of the Suzuki 2-group with the trace central character.**

Let `E` be algebraically closed of characteristic zero and let `W` be a simple
`E[P]`-module, `P = TwoGroup n (SuzukiField n)`, on which the centre acts by the
character `b ↦ (-1)^(Tr b)`.  Then

  `dim W = h`.

The proof is the Heisenberg one.  Write `Z_λ` for the elements `(a,b)` with
`a ∈ {0,1}`; by `absTrace_pairing_eq_zero_iff` these are exactly the `x ∈ P`
with `λ([x,y]) = 1` for every `y`.

* Off `Z_λ` the character vanishes: conjugating `x` by a suitable `y` multiplies
  `ρ x` by `-1`, so the trace is its own negative.
* On `Z_λ` the operator `ρ x` is a scalar -- on the centre by hypothesis, on the
  rest of `Z_λ` because it commutes with everything and `E` is algebraically
  closed -- so `χ(x) χ(x⁻¹) = (dim W)^2`.
* Orthonormality of the character of a simple module then reads
  `|Z_λ| (dim W)^2 = |P|`, i.e. `2q (dim W)^2 = q^2`, so `(dim W)^2 = q/2 = h^2`.
-/

namespace Suzuki

open Representation Module Finset

variable {n : ℕ} {E : Type} [Field E]

theorem absTrace_sq_self (x : SuzukiField n) : absTrace n x ^ 2 = absTrace n x := by
  have h1 : absTrace n x ^ 2 = absTrace n (x ^ 2) := by
    unfold absTrace
    rw [sum_pow_char (p := 2)]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, absTrace_sq]

theorem absTrace_eq_zero_or_one (x : SuzukiField n) :
    absTrace n x = 0 ∨ absTrace n x = 1 := by
  have h := absTrace_sq_self x
  have h0 : absTrace n x * (absTrace n x - 1) = 0 := by
    have : absTrace n x * absTrace n x = absTrace n x := by rw [← sq]; exact h
    rw [mul_sub, mul_one, this, sub_self]
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (sub_eq_zero.mp h1)

open scoped Classical in
/-- The nontrivial character of the centre of the Suzuki 2-group attached to the
absolute trace: `b ↦ (-1)^(Tr b)`. -/
noncomputable def traceSign (n : ℕ) (E : Type) [Field E] (b : SuzukiField n) : E :=
  if absTrace n b = 0 then 1 else -1

open scoped Classical in
theorem traceSign_ne_zero (b : SuzukiField n) : traceSign n E b ≠ 0 := by
  unfold traceSign
  split
  · exact one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero

open scoped Classical in
theorem traceSign_of_eq_zero {b : SuzukiField n} (hb : absTrace n b = 0) :
    traceSign n E b = 1 := by
  unfold traceSign; simp [hb]

open scoped Classical in
theorem traceSign_of_ne_zero {b : SuzukiField n} (hb : absTrace n b ≠ 0) :
    traceSign n E b = -1 := by
  unfold traceSign; simp [hb]

theorem traceSign_add (b b' : SuzukiField n) :
    traceSign n E (b + b') = traceSign n E b * traceSign n E b' := by
  have hadd := absTrace_add (n := n) b b'
  rcases absTrace_eq_zero_or_one (n := n) b with hb | hb <;>
    rcases absTrace_eq_zero_or_one (n := n) b' with hb' | hb'
  · rw [traceSign_of_eq_zero (by rw [hadd, hb, hb']; ring),
      traceSign_of_eq_zero hb, traceSign_of_eq_zero hb']; ring
  · rw [traceSign_of_ne_zero (by rw [hadd, hb, hb']; simp),
      traceSign_of_eq_zero hb, traceSign_of_ne_zero (by rw [hb']; exact one_ne_zero)]; ring
  · rw [traceSign_of_ne_zero (by rw [hadd, hb, hb']; simp),
      traceSign_of_ne_zero (by rw [hb]; exact one_ne_zero), traceSign_of_eq_zero hb']; ring
  · rw [traceSign_of_eq_zero (by rw [hadd, hb, hb']; exact CharTwo.add_self_eq_zero 1),
      traceSign_of_ne_zero (by rw [hb]; exact one_ne_zero),
      traceSign_of_ne_zero (by rw [hb']; exact one_ne_zero)]; ring

/-- **Schur's lemma, in the form used below.**  An endomorphism commuting with an
irreducible representation over an algebraically closed field is a scalar. -/
theorem exists_scalar_of_intertwines [IsAlgClosed E] {G : Type} [Group G] {V : Type}
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] (ρ : Representation E G V)
    [ρ.IsIrreducible] (f : V →ₗ[E] V) (hf : ∀ (g : G) (v : V), f (ρ g v) = ρ g (f v)) :
    ∃ c : E, ∀ v, f v = c • v := by
  classical
  set F : IntertwiningMap ρ ρ := f.intertwiningMap_of_isIntertwiningMap ρ ρ hf with hF
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 F
  refine ⟨c, fun v => ?_⟩
  have := congrArg (fun (G : IntertwiningMap ρ ρ) => G v) hc
  simpa [hF] using this.symm

section Module

variable [CharZero E] [IsAlgClosed E]
variable {W : Type} [AddCommGroup W] [Module E W] [FiniteDimensional E W]

omit [CharZero E] [IsAlgClosed E] [FiniteDimensional E W] in
/-- Conjugation multiplies `ρ x` by the value of the central character on the
commutator. -/
theorem rho_conj (ρ : Representation E (TwoGroup n (SuzukiField n)) W)
    (hcentral : ∀ (b : SuzukiField n) (w : W), ρ (TwoGroup.central b) w = traceSign n E b • w)
    (x y : TwoGroup n (SuzukiField n)) (w : W) :
    ρ (y * x * y⁻¹) w = traceSign n E (pairing n y.a x.a) • ρ x w := by
  have hxy : y * x * y⁻¹ = TwoGroup.central (pairing n y.a x.a) * x := by
    have hc := commutator_pairing y x
    calc y * x * y⁻¹ = y * x * y⁻¹ * x⁻¹ * x := by group
      _ = TwoGroup.central (pairing n y.a x.a) * x := by rw [hc]
  rw [hxy, map_mul]
  simp only [Module.End.mul_apply]
  exact hcentral _ _

omit [IsAlgClosed E] [FiniteDimensional E W] in
/-- **The character vanishes off the λ-radical.** -/
theorem char_eq_zero_off_radical (ρ : Representation E (TwoGroup n (SuzukiField n)) W)
    (hcentral : ∀ (b : SuzukiField n) (w : W), ρ (TwoGroup.central b) w = traceSign n E b • w)
    (x : TwoGroup n (SuzukiField n)) (hx : ¬ (x.a = 0 ∨ x.a = 1)) :
    ρ.character x = 0 := by
  obtain ⟨y0, hy0⟩ : ∃ y0 : SuzukiField n, absTrace n (pairing n x.a y0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx ((absTrace_pairing_eq_zero_iff (n := n) x.a).mp hcon)
  set y : TwoGroup n (SuzukiField n) := ⟨y0, 0⟩ with hy
  have hsign : traceSign n E (pairing n y.a x.a) = -1 := by
    refine traceSign_of_ne_zero ?_
    rw [pairing_comm]
    exact hy0
  have hop : ρ (y * x * y⁻¹) = -(ρ x) := by
    ext w
    rw [rho_conj ρ hcentral x y w, hsign]
    simp
  have h1 : ρ.character (y * x * y⁻¹) = - ρ.character x := by
    unfold Representation.character
    rw [hop, map_neg]
  rw [Representation.char_conj] at h1
  have h2 : (2 : E) * ρ.character x = 0 := by
    rw [two_mul]
    nth_rewrite 2 [h1]
    ring
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

omit [CharZero E] in
/-- **On the λ-radical the representation is scalar.** -/
theorem exists_scalar_on_radical (ρ : Representation E (TwoGroup n (SuzukiField n)) W)
    [ρ.IsIrreducible]
    (hcentral : ∀ (b : SuzukiField n) (w : W), ρ (TwoGroup.central b) w = traceSign n E b • w)
    (x : TwoGroup n (SuzukiField n)) (hx : x.a = 0 ∨ x.a = 1) :
    ∃ c : E, ∀ w, ρ x w = c • w := by
  rcases hx with h0 | h1
  · refine ⟨traceSign n E x.b, fun w => ?_⟩
    have hxc : x = TwoGroup.central x.b := by
      ext
      · simpa [TwoGroup.central] using h0
      · rfl
    rw [hxc]
    exact hcentral _ _
  · refine exists_scalar_of_intertwines ρ (ρ x) ?_
    intro g w
    have hxg : x * g = TwoGroup.central (pairing n x.a g.a) * (g * x) := by
      have hc := commutator_pairing x g
      calc x * g = x * g * x⁻¹ * g⁻¹ * (g * x) := by group
        _ = TwoGroup.central (pairing n x.a g.a) * (g * x) := by rw [hc]
    have hp : traceSign n E (pairing n x.a g.a) = 1 := by
      refine traceSign_of_eq_zero ?_
      exact (absTrace_pairing_eq_zero_iff (n := n) x.a).mpr (Or.inr h1) g.a
    have e1 : ρ (x * g) w = ρ x (ρ g w) := by rw [map_mul]; rfl
    have e2 : ρ (TwoGroup.central (pairing n x.a g.a) * (g * x)) w
        = traceSign n E (pairing n x.a g.a) • ρ g (ρ x w) := by
      rw [map_mul, map_mul]
      simp only [Module.End.mul_apply]
      exact hcentral _ _
    rw [← e1, hxg, e2, hp, one_smul]

/-- **The dimension of a simple `E[P]`-module with the trace central character
is `h`.** -/
theorem finrank_eq_h_of_traceCentralChar (ρ : Representation E (TwoGroup n (SuzukiField n)) W)
    [ρ.IsIrreducible]
    (hcentral : ∀ (b : SuzukiField n) (w : W), ρ (TwoGroup.central b) w = traceSign n E b • w) :
    Module.finrank E W = h n := by
  classical
  set d : ℕ := Module.finrank E W with hd
  have hchar_scalar : ∀ (x : TwoGroup n (SuzukiField n)) (c : E),
      (∀ w, ρ x w = c • w) → ρ.character x = c * (d : E) := by
    intro x c hc
    have hEnd : ρ x = c • (LinearMap.id : W →ₗ[E] W) := by
      ext w; simpa using hc w
    unfold Representation.character
    rw [hEnd, map_smul, LinearMap.trace_id, smul_eq_mul, hd]
  have hterm : ∀ x : TwoGroup n (SuzukiField n),
      ρ.character x * ρ.character x⁻¹ = if (x.a = 0 ∨ x.a = 1) then (d : E) ^ 2 else 0 := by
    intro x
    by_cases hx : (x.a = 0 ∨ x.a = 1)
    · rw [if_pos hx]
      have hxinv : x⁻¹.a = x.a := rfl
      obtain ⟨c, hc⟩ := exists_scalar_on_radical ρ hcentral x hx
      obtain ⟨c', hc'⟩ := exists_scalar_on_radical ρ hcentral x⁻¹ (by rw [hxinv]; exact hx)
      rw [hchar_scalar x c hc, hchar_scalar x⁻¹ c' hc']
      rcases eq_or_ne (d : E) 0 with hd0 | hd0
      · rw [hd0]; ring
      · have hnt : Nontrivial W := by
          refine Module.nontrivial_of_finrank_pos (R := E) ?_
          rw [← hd]
          exact Nat.pos_of_ne_zero fun hcon => hd0 (by rw [hcon]; simp)
        obtain ⟨w, hw⟩ := exists_ne (0 : W)
        have hone : ρ x (ρ x⁻¹ w) = w := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
          rfl
        rw [hc' w, map_smul, hc w, smul_smul] at hone
        have hz : (c' * c - 1) • w = 0 := by
          rw [sub_smul, one_smul, hone, sub_self]
        have hcc : c * c' = 1 := by
          rcases smul_eq_zero.mp hz with hzz | hzz
          · rw [mul_comm]; exact sub_eq_zero.mp hzz
          · exact absurd hzz hw
        calc c * (d : E) * (c' * (d : E)) = (c * c') * (d : E) ^ 2 := by ring
          _ = (d : E) ^ 2 := by rw [hcc, one_mul]
    · rw [if_neg hx, char_eq_zero_off_radical ρ hcentral x hx, zero_mul]
  -- sum the terms
  have hfilter : Finset.univ.filter (fun a : SuzukiField n => a = 0 ∨ a = 1)
      = ({0, 1} : Finset (SuzukiField n)) := by
    ext a; simp
  have hsum : ∑ x : TwoGroup n (SuzukiField n), ρ.character x * ρ.character x⁻¹
      = ((2 * q n : ℕ) : E) * (d : E) ^ 2 := by
    have step0 : ∑ x : TwoGroup n (SuzukiField n), ρ.character x * ρ.character x⁻¹
        = ∑ p : SuzukiField n × SuzukiField n,
            (if (p.1 = 0 ∨ p.1 = 1) then (d : E) ^ 2 else 0) := by
      rw [Finset.sum_congr rfl (fun x _ => hterm x)]
      exact Fintype.sum_equiv (TwoGroup.equivProd) _ _ (fun x => rfl)
    rw [step0, Fintype.sum_prod_type]
    have step2 : ∀ a : SuzukiField n,
        (∑ _b : SuzukiField n, (if (a = 0 ∨ a = 1) then (d : E) ^ 2 else 0))
          = if (a = 0 ∨ a = 1) then ((q n : ℕ) : E) * (d : E) ^ 2 else 0 := by
      intro a
      rw [Finset.sum_const, Finset.card_univ]
      by_cases ha : (a = 0 ∨ a = 1)
      · rw [if_pos ha, if_pos ha, nsmul_eq_mul]
        congr 1
        rw [← Nat.card_eq_fintype_card, field_card]
      · rw [if_neg ha, if_neg ha, smul_zero]
    simp only [step2]
    rw [← Finset.sum_filter, hfilter, Finset.sum_pair (zero_ne_one), Nat.cast_mul]
    push_cast
    ring
  have hq0 : (0 : ℕ) < q n := lt_trans Nat.zero_lt_one (q_gt_one n)
  haveI : Invertible ((Nat.card (TwoGroup n (SuzukiField n)) : E)) := by
    refine invertibleOfNonzero ?_
    rw [twoGroup_card]
    have hpos : (0 : ℕ) < q n ^ 2 := by positivity
    exact_mod_cast Nat.cast_ne_zero.mpr hpos.ne'
  have horth := Representation.char_orthonormal ρ ρ
  rw [hsum, twoGroup_card] at horth
  rw [if_pos (Nonempty.intro (Representation.Equiv.refl ρ))] at horth
  have hqE : ((q n : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
  have h1 : ((q n ^ 2 : ℕ) : E) = ((q n : ℕ) : E) ^ 2 := by push_cast; ring
  have h2 : ((2 * q n : ℕ) : E) = 2 * ((q n : ℕ) : E) := by push_cast; ring
  rw [h1, h2] at horth
  field_simp at horth
  have hq2 : ((q n : ℕ) : E) = 2 * ((h n : ℕ) : E) ^ 2 := by
    have := q_eq n
    exact_mod_cast congrArg (fun m : ℕ => (m : E)) this
  rw [hq2] at horth
  have hd2 : (d : E) ^ 2 = ((h n : ℕ) : E) ^ 2 := mul_left_cancel₀ two_ne_zero horth
  have hnat : d ^ 2 = h n ^ 2 := by exact_mod_cast hd2
  exact Nat.pow_left_injective (by norm_num) hnat

end Module



section Radical

variable {E : Type} [Field E] [CharZero E]

/-- The λ-radical of the Suzuki 2-group at the trace character, as a subgroup:
the elements `(a,b)` with `a ∈ {0,1}`. -/
def radicalSubgroup (n : ℕ) : Subgroup (TwoGroup n (SuzukiField n)) where
  carrier := {x | x.a = 0 ∨ x.a = 1}
  mul_mem' := by
    rintro x y (hx | hx) (hy | hy) <;>
      simp only [Set.mem_setOf_eq, TwoGroup.mul_a, hx, hy, zero_add, add_zero] <;>
      simp [CharTwo.add_self_eq_zero]
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro x (hx | hx)
    · exact Or.inl hx
    · exact Or.inr hx

theorem mem_radicalSubgroup {n : ℕ} {x : TwoGroup n (SuzukiField n)} :
    x ∈ radicalSubgroup n ↔ (x.a = 0 ∨ x.a = 1) := Iff.rfl

/-- The radical is `{a ∈ {0,1}} × F_q`. -/
def radicalEquiv (n : ℕ) :
    (radicalSubgroup n) ≃ ({a : SuzukiField n // a = 0 ∨ a = 1} × SuzukiField n) where
  toFun x := (⟨x.1.a, x.2⟩, x.1.b)
  invFun p := ⟨⟨p.1.1, p.2⟩, p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The radical has order `2q`. -/
theorem card_radicalSubgroup (n : ℕ) :
    Nat.card (radicalSubgroup n) = 2 * q n := by
  classical
  rw [Nat.card_congr (radicalEquiv n), Nat.card_prod, field_card]
  congr 1
  have hfilter : Finset.univ.filter (fun a : SuzukiField n => a = 0 ∨ a = 1)
      = ({0, 1} : Finset (SuzukiField n)) := by ext a; simp
  letI := Fintype.ofFinite (SuzukiField n)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfilter,
    Finset.card_pair (zero_ne_one)]

/-- The radical has index `h^2`. -/
theorem index_radicalSubgroup (n : ℕ) : (radicalSubgroup n).index = h n ^ 2 := by
  have hcard := Subgroup.index_mul_card (radicalSubgroup n)
  rw [card_radicalSubgroup, twoGroup_card] at hcard
  have hpos : 0 < 4 * h n ^ 2 := by
    have := h_pos n
    positivity
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc (radicalSubgroup n).index * (4 * h n ^ 2)
      = (radicalSubgroup n).index * (2 * q n) := by rw [q_eq]; ring
    _ = q n ^ 2 := hcard
    _ = h n ^ 2 * (4 * h n ^ 2) := by rw [q_eq]; ring

variable {W : Type} [AddCommGroup W] [Module E W] [FiniteDimensional E W]

/-- **The lower bound.**  A nonzero module on which the centre acts by the trace
character has dimension at least `h`: one operator `ρ x` for each coset of the
λ-radical gives a linearly independent family in `End(W)`, because the character
vanishes off the radical; hence `h^2 ≤ (dim W)^2`. -/
theorem h_le_finrank_of_traceCentralChar
    (ρ : Representation E (TwoGroup n (SuzukiField n)) W)
    (hcentral : ∀ (b : SuzukiField n) (w : W), ρ (TwoGroup.central b) w = traceSign n E b • w)
    (hne : Module.finrank E W ≠ 0) : h n ≤ Module.finrank E W := by
  classical
  letI : Fintype (TwoGroup n (SuzukiField n) ⧸ radicalSubgroup n) := Fintype.ofFinite _
  set ι := TwoGroup n (SuzukiField n) ⧸ radicalSubgroup n with hι
  have hdW : ((Module.finrank E W : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.mpr hne
  have hout : ∀ c c' : ι,
      ((Quotient.out c)⁻¹ * Quotient.out c' ∈ radicalSubgroup n) → c = c' := by
    intro c c' hmem
    have h1 : ((Quotient.out c : TwoGroup n (SuzukiField n)) : ι)
        = ((Quotient.out c' : TwoGroup n (SuzukiField n)) : ι) := QuotientGroup.eq.mpr hmem
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h1
  have hli : LinearIndependent E (fun c : ι => ρ (Quotient.out c)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg c₀
    have key : ∀ c : ι,
        LinearMap.trace E W (ρ ((Quotient.out c₀)⁻¹) * (g c • ρ (Quotient.out c)))
          = if c = c₀ then g c₀ * ((Module.finrank E W : ℕ) : E) else 0 := by
      intro c
      rw [Algebra.mul_smul_comm, map_smul, ← map_mul]
      by_cases hc : c = c₀
      · subst hc
        rw [if_pos rfl, inv_mul_cancel]
        rw [show LinearMap.trace E W (ρ 1) = ρ.character 1 from rfl,
          Representation.char_one, smul_eq_mul]
      · rw [if_neg hc]
        have hnm : ¬ ((Quotient.out c₀)⁻¹ * Quotient.out c ∈ radicalSubgroup n) :=
          fun hm => hc (hout c₀ c hm).symm
        rw [show LinearMap.trace E W (ρ ((Quotient.out c₀)⁻¹ * Quotient.out c))
            = ρ.character _ from rfl,
          char_eq_zero_off_radical ρ hcentral _
            (by simpa [mem_radicalSubgroup] using hnm), smul_zero]
    have hsum : (0 : E) = ∑ c : ι,
        (if c = c₀ then g c₀ * ((Module.finrank E W : ℕ) : E) else 0) := by
      calc (0 : E)
          = LinearMap.trace E W
              (ρ ((Quotient.out c₀)⁻¹) * ∑ c : ι, g c • ρ (Quotient.out c)) := by
            rw [hg, mul_zero, map_zero]
        _ = ∑ c : ι, LinearMap.trace E W
              (ρ ((Quotient.out c₀)⁻¹) * (g c • ρ (Quotient.out c))) := by
            rw [Finset.mul_sum, map_sum]
        _ = _ := Finset.sum_congr rfl (fun c _ => key c)
    rw [Finset.sum_ite_eq' Finset.univ c₀
      (fun _ => g c₀ * ((Module.finrank E W : ℕ) : E))] at hsum
    simp only [Finset.mem_univ, if_true] at hsum
    exact (mul_eq_zero.mp hsum.symm).resolve_right hdW
  have hcard := hli.fintype_card_le_finrank
  rw [Module.finrank_linearMap] at hcard
  have hindex : Fintype.card ι = h n ^ 2 := by
    rw [← Nat.card_eq_fintype_card, hι, ← Subgroup.index_eq_card]
    exact index_radicalSubgroup n
  rw [hindex] at hcard
  refine (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp ?_
  rw [pow_two (Module.finrank E W)]
  exact hcard

end Radical

end Suzuki
