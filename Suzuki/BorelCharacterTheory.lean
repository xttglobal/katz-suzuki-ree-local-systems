/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Suzuki.BorelCentre
public import Mathlib.RepresentationTheory.Character

@[expose] public section

/-! **Ledger row 19: the character theory of the Borel group.**

Let `E` be an algebraically closed field of characteristic zero and let `V` be a
faithful irreducible `E[B]`-module of dimension `D = h(q-1)`, where
`B = P ⋊ F_q^*` is the Borel group of the local tower.  This file proves the
three invariant dimensions the Euler-characteristic computation needs:

    dim End(V)^B = 1,  dim End(V)^P = q-1,  dim End(V)^(Z P) = h^2 (q-1).

The argument is:

* `Z = Z(P)` is normal in `B`, so `V^Z` is a subrepresentation; irreducibility
  makes it `0` or `V`, and faithfulness rules out `V`.  Hence `Σ_z ρ z = 0`.
* Therefore `Σ_b χ(z_b · g) = 0` for **every** `g ∈ B`.
* The tame torus is transitive on `Z \ {1}` (`borelCentre_conj_transitive`), so
  `χ` is constant there; with `χ(1) = D` the vanishing sum forces the value
  `-h`, and the Z-invariant dimension follows by orthogonality.
* If `g` has nontrivial tame part then all `z_b · g` are conjugate to `g`
  (conjugating `g` by `z_{b'}` gives `g · z_{(u+1)b'}` with `u ≠ 1`), so
  `q · χ(g) = 0` and `χ` vanishes off `P`.  The character sum over `B` therefore
  collapses to the sum over `P`, and Schur's `dim End(V)^B = 1` gives
  `dim End(V)^P = q - 1`.
-/

namespace Suzuki

open Representation Module

instance twoGroupFinite (n : ℕ) : Finite (TwoGroup n (SuzukiField n)) :=
  Finite.of_equiv _ (TwoGroup.equivProd (n := n) (k := SuzukiField n)).symm

noncomputable instance suzukiFieldFintype (n : ℕ) : Fintype (SuzukiField n) :=
  Fintype.ofFinite _

noncomputable instance multiplicativeSuzukiFieldFintype (n : ℕ) :
    Fintype (Multiplicative (SuzukiField n)) := Fintype.ofFinite _

noncomputable instance twoGroupFintype (n : ℕ) : Fintype (TwoGroup n (SuzukiField n)) :=
  Fintype.ofFinite _

noncomputable instance borelGroupFintype (n : ℕ) : Fintype (BorelGroup n) :=
  Fintype.ofFinite _

theorem card_multiplicative_suzukiField (n : ℕ) :
    Nat.card (Multiplicative (SuzukiField n)) = q n := field_card n

variable {n : ℕ} {E : Type} [Field E]
variable {V : Type} [AddCommGroup V] [Module E V]

theorem rep_mul_apply {G : Type*} [Group G] (ρ : Representation E G V) (x y : G) (v : V) :
    ρ (x * y) v = ρ x (ρ y v) := by rw [map_mul]; rfl

/-- The restriction of a Borel representation to the wild subgroup `P`. -/
noncomputable def wildRep (ρ : Representation E (BorelGroup n) V) :
    Representation E (TwoGroup n (SuzukiField n)) V :=
  ρ.comp SemidirectProduct.inl

/-- The restriction of a Borel representation to the centre `Z(P)`. -/
noncomputable def centreRep (ρ : Representation E (BorelGroup n) V) :
    Representation E (Multiplicative (SuzukiField n)) V :=
  ρ.comp (borelCentre n)

@[simp] theorem wildRep_apply (ρ : Representation E (BorelGroup n) V)
    (x : TwoGroup n (SuzukiField n)) : wildRep ρ x = ρ (SemidirectProduct.inl x) := rfl

@[simp] theorem centreRep_apply (ρ : Representation E (BorelGroup n) V)
    (b : Multiplicative (SuzukiField n)) : centreRep ρ b = ρ (borelCentre n b) := rfl

/-- The `Z(P)`-invariants form a subrepresentation of the whole Borel group,
because `Z(P)` is normal. -/
noncomputable def centreInvariantsSub (ρ : Representation E (BorelGroup n) V) :
    Subrepresentation ρ where
  toSubmodule := Representation.invariants (centreRep ρ)
  apply_mem_toSubmodule g v hv := by
    intro b
    have hconj := borelCentre_conj (n := n) g⁻¹ b
    rw [inv_inv] at hconj
    have hgrp : borelCentre n b * g = g * borelCentre n (Multiplicative.ofAdd
        ((g⁻¹.right : SuzukiField n) ^ (h n + 1) * Multiplicative.toAdd b)) := by
      rw [← hconj]; group
    have hv' : ρ (borelCentre n (Multiplicative.ofAdd
        ((g⁻¹.right : SuzukiField n) ^ (h n + 1) * Multiplicative.toAdd b))) v = v :=
      hv _
    show ρ (borelCentre n b) (ρ g v) = ρ g v
    calc ρ (borelCentre n b) (ρ g v) = ρ (borelCentre n b * g) v := by
          rw [map_mul]; rfl
      _ = ρ (g * borelCentre n (Multiplicative.ofAdd
            ((g⁻¹.right : SuzukiField n) ^ (h n + 1) * Multiplicative.toAdd b))) v := by
          rw [hgrp]
      _ = ρ g (ρ (borelCentre n (Multiplicative.ofAdd
            ((g⁻¹.right : SuzukiField n) ^ (h n + 1) * Multiplicative.toAdd b))) v) := by
          rw [map_mul]; rfl
      _ = ρ g v := by rw [hv']

/-- The centre of the wild inertia acts nontrivially.  This is all the
faithfulness the character computation needs; it is strictly weaker than
faithfulness of the whole Borel action. -/
def CentreActsNontrivially (ρ : Representation E (BorelGroup n) V) : Prop :=
  ∃ b : Multiplicative (SuzukiField n), ρ (borelCentre n b) ≠ 1

/-- **The centre acts without invariants.** -/
theorem centre_invariants_eq_bot (ρ : Representation E (BorelGroup n) V)
    [ρ.IsIrreducible] (hZ : CentreActsNontrivially ρ) :
    Representation.invariants (centreRep ρ) = (⊥ : Submodule E V) := by
  rcases IsSimpleOrder.eq_bot_or_eq_top (centreInvariantsSub ρ) with hb | ht
  · exact congrArg Subrepresentation.toSubmodule hb
  · exfalso
    have htop : Representation.invariants (centreRep ρ) = (⊤ : Submodule E V) :=
      congrArg Subrepresentation.toSubmodule ht
    obtain ⟨b, hbne⟩ := hZ
    refine hbne ?_
    have hv : ∀ v : V, ρ (borelCentre n b) v = v := by
      intro v
      have : v ∈ Representation.invariants (centreRep ρ) := by rw [htop]; trivial
      exact this b
    ext v
    simpa using hv v

theorem fintype_card_centre (n : ℕ) :
    Fintype.card (Multiplicative (SuzukiField n)) = q n := by
  rw [← Nat.card_eq_fintype_card]
  exact card_multiplicative_suzukiField n

/-- The sum of the centre operators vanishes on a faithful irreducible module. -/
theorem centre_sum_eq_zero (ρ : Representation E (BorelGroup n) V) [ρ.IsIrreducible]
    (hZ : CentreActsNontrivially ρ) :
    ∑ b : Multiplicative (SuzukiField n), ρ (borelCentre n b) = 0 := by
  have hbot := centre_invariants_eq_bot ρ hZ
  ext v
  have hmem : (∑ b : Multiplicative (SuzukiField n), ρ (borelCentre n b)) v ∈
      Representation.invariants (centreRep ρ) := by
    intro b₀
    show ρ (borelCentre n b₀)
      ((∑ b : Multiplicative (SuzukiField n), ρ (borelCentre n b)) v) = _
    calc ρ (borelCentre n b₀)
          ((∑ b : Multiplicative (SuzukiField n), ρ (borelCentre n b)) v)
        = ∑ b : Multiplicative (SuzukiField n), ρ (borelCentre n (b₀ * b)) v := by
          rw [LinearMap.sum_apply, map_sum]
          exact Finset.sum_congr rfl fun b _ => by
            rw [map_mul (borelCentre n) b₀ b, rep_mul_apply]
      _ = ∑ b : Multiplicative (SuzukiField n), ρ (borelCentre n b) v :=
          Fintype.sum_equiv (Equiv.mulLeft b₀) _ _ fun b => rfl
      _ = (∑ b : Multiplicative (SuzukiField n), ρ (borelCentre n b)) v :=
          (LinearMap.sum_apply _ _ _).symm
  rw [hbot] at hmem
  simpa using hmem

variable [FiniteDimensional E V]

omit [FiniteDimensional E V] in
/-- For every `g`, the character sums to zero over the centre coset of `g`. -/
theorem char_centre_mul_sum (ρ : Representation E (BorelGroup n) V) [ρ.IsIrreducible]
    (hZ : CentreActsNontrivially ρ) (g : BorelGroup n) :
    ∑ b : Multiplicative (SuzukiField n), ρ.character (borelCentre n b * g) = 0 := by
  have h0 := centre_sum_eq_zero ρ hZ
  calc ∑ b : Multiplicative (SuzukiField n), ρ.character (borelCentre n b * g)
      = ∑ b : Multiplicative (SuzukiField n),
          LinearMap.trace E V (ρ (borelCentre n b) * ρ g) := by
        exact Finset.sum_congr rfl fun b _ => by rw [Representation.character, map_mul]
    _ = LinearMap.trace E V
          ((∑ b : Multiplicative (SuzukiField n), ρ (borelCentre n b)) * ρ g) := by
        rw [Finset.sum_mul, map_sum]
    _ = 0 := by rw [h0, zero_mul, map_zero]

omit [FiniteDimensional E V] in
/-- Conjugating `g` by a central element shifts it inside its centre coset. -/
theorem borelCentre_mul_conj (g : BorelGroup n) (b : Multiplicative (SuzukiField n)) :
    borelCentre n b * g * (borelCentre n b)⁻¹ =
      g * borelCentre n (Multiplicative.ofAdd
        ((g⁻¹.right : SuzukiField n) ^ (h n + 1) * Multiplicative.toAdd b +
          Multiplicative.toAdd b)) := by
  have hconj := borelCentre_conj (n := n) g⁻¹ b
  rw [inv_inv] at hconj
  rw [borelCentre_inv]
  calc borelCentre n b * g * borelCentre n b
      = g * (g⁻¹ * borelCentre n b * g) * borelCentre n b := by group
    _ = g * (borelCentre n (Multiplicative.ofAdd
          ((g⁻¹.right : SuzukiField n) ^ (h n + 1) * Multiplicative.toAdd b)) *
            borelCentre n b) := by rw [hconj]; group
    _ = g * borelCentre n (Multiplicative.ofAdd
          ((g⁻¹.right : SuzukiField n) ^ (h n + 1) * Multiplicative.toAdd b +
            Multiplicative.toAdd b)) := by rw [← map_mul]; rfl

variable [CharZero E]

omit [FiniteDimensional E V] in
/-- **The character vanishes off the wild subgroup.** -/
theorem char_eq_zero_of_right_ne_one (hn : 1 ≤ n) (ρ : Representation E (BorelGroup n) V)
    [ρ.IsIrreducible] (hZ : CentreActsNontrivially ρ) (g : BorelGroup n) (hg : g.right ≠ 1) :
    ρ.character g = 0 := by
  set u : SuzukiField n := (g⁻¹.right : SuzukiField n) ^ (h n + 1) with hu
  have hune : u ≠ 1 := by
    intro huu
    apply hg
    have hne : ((g⁻¹.right : (SuzukiField n)ˣ) : SuzukiField n) ≠ 0 := Units.ne_zero _
    have := tame_pow_eq_one hn _ hne (by rw [← hu, huu])
    have hgi : g⁻¹.right = 1 := Units.ext this
    have : g.right⁻¹ = 1 := hgi
    simpa using this
  have hu1 : u + 1 ≠ 0 := by
    intro hc
    refine hune ?_
    have hstep : u + (1 + 1) = 0 + 1 := by rw [← add_assoc, hc]
    simpa [CharTwo.add_self_eq_zero] using hstep
  have hconst : ∀ c : SuzukiField n,
      ρ.character (g * borelCentre n (Multiplicative.ofAdd c)) = ρ.character g := by
    intro c
    have hb : ∃ b : SuzukiField n, u * b + b = c :=
      ⟨c / (u + 1), by field_simp⟩
    obtain ⟨b, hbc⟩ := hb
    have := Representation.char_conj ρ g (borelCentre n (Multiplicative.ofAdd b))
    rw [borelCentre_mul_conj] at this
    rw [← hbc]
    simpa [hu] using this
  have hsum := char_centre_mul_sum ρ hZ g
  have hcomm : ∀ b : Multiplicative (SuzukiField n),
      ρ.character (borelCentre n b * g) = ρ.character g := by
    intro b
    rw [Representation.char_mul_comm]
    exact hconst (Multiplicative.toAdd b)
  rw [Finset.sum_congr rfl fun b _ => hcomm b, Finset.sum_const, Finset.card_univ,
    fintype_card_centre] at hsum
  have hq : ((q n : E)) ≠ 0 := by
    have hpos : (0 : ℕ) < q n := lt_trans Nat.zero_lt_one (q_gt_one n)
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have := hsum
  rw [nsmul_eq_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hq

omit [CharZero E] in
theorem D_cast (n : ℕ) : (D n : E) = (h n : E) * ((q n : E) - 1) := by
  have h1 : (1 : ℕ) ≤ q n := (q_gt_one n).le
  rw [D]
  push_cast [Nat.cast_sub h1]
  ring

theorem q_cast_sub_one_ne_zero (n : ℕ) : ((q n : E) - 1) ≠ 0 := by
  have h1 : (1 : ℕ) < q n := q_gt_one n
  have hne : (1 : E) ≠ (q n : E) := by exact_mod_cast h1.ne
  exact fun hc => hne (sub_eq_zero.mp hc).symm

omit [FiniteDimensional E V] [CharZero E] in
/-- All nonzero central elements are conjugate in `B`, so the character is
constant on them. -/
theorem char_centre_const (hn : 1 ≤ n) (ρ : Representation E (BorelGroup n) V)
    (b b' : SuzukiField n) (hb : b ≠ 0) (hb' : b' ≠ 0) :
    ρ.character (borelCentre n (Multiplicative.ofAdd b)) =
      ρ.character (borelCentre n (Multiplicative.ofAdd b')) := by
  obtain ⟨g, hg⟩ := borelCentre_conj_transitive hn b b' hb hb'
  rw [← hg, Representation.char_conj]

/-- **The character takes the value `-h` on the nonzero centre.** -/
theorem char_centre_value (hn : 1 ≤ n) (ρ : Representation E (BorelGroup n) V)
    [ρ.IsIrreducible] (hZ : CentreActsNontrivially ρ) (hdim : finrank E V = D n)
    (b : SuzukiField n) (hb : b ≠ 0) :
    ρ.character (borelCentre n (Multiplicative.ofAdd b)) = -(h n : E) := by
  classical
  set α : E := ρ.character (borelCentre n (Multiplicative.ofAdd b)) with hα
  have hsum := char_centre_mul_sum ρ hZ 1
  simp only [mul_one] at hsum
  have hsplit : ∑ x : Multiplicative (SuzukiField n), ρ.character (borelCentre n x) =
      ρ.character (borelCentre n 1) +
        ∑ x ∈ ({1} : Finset (Multiplicative (SuzukiField n)))ᶜ,
          ρ.character (borelCentre n x) :=
    Fintype.sum_eq_add_sum_compl 1 _
  have hconst : ∀ x ∈ ({1} : Finset (Multiplicative (SuzukiField n)))ᶜ,
      ρ.character (borelCentre n x) = α := by
    intro x hx
    have hx0 : Multiplicative.toAdd x ≠ 0 := by
      simp only [Finset.mem_compl, Finset.mem_singleton] at hx
      intro hc
      exact hx (by simpa using congrArg Multiplicative.ofAdd hc)
    rw [hα]
    exact char_centre_const hn ρ _ _ hx0 hb
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_compl,
    Finset.card_singleton, fintype_card_centre] at hsplit
  have hone : ρ.character (borelCentre n 1) = (D n : E) := by
    rw [map_one, Representation.char_one, hdim]
  rw [hone] at hsplit
  rw [hsplit] at hsum
  have hq1 : (1 : ℕ) ≤ q n := (q_gt_one n).le
  have hcast : ((q n - 1 : ℕ) : E) = (q n : E) - 1 := by
    push_cast [Nat.cast_sub hq1]; ring
  rw [nsmul_eq_mul, hcast, D_cast] at hsum
  have hne := q_cast_sub_one_ne_zero (E := E) n
  have hfac : ((q n : E) - 1) * ((h n : E) + α) = 0 := by linear_combination hsum
  rcases mul_eq_zero.mp hfac with hc | hc
  · exact absurd hc hne
  · linear_combination hc

variable [IsAlgClosed E]

/-- **`dim End(V)^B = 1`**, by Schur's lemma. -/
theorem endDim_borel (ρ : Representation E (BorelGroup n) V) [ρ.IsIrreducible] :
    finrank E (Representation.IntertwiningMap ρ ρ) = 1 := by
  classical
  haveI : Invertible (Nat.card (BorelGroup n) : E) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos).ne')
  have h1 := Representation.char_orthonormal ρ ρ
  rw [Representation.card_inv_mul_sum_char_mul_char_eq_finrank] at h1
  rw [if_pos ⟨Representation.Equiv.refl ρ⟩] at h1
  exact_mod_cast h1

omit [IsAlgClosed E] in
theorem q_cast_ne_zero (n : ℕ) : ((q n : E)) ≠ 0 :=
  Nat.cast_ne_zero.mpr (lt_trans Nat.zero_lt_one (q_gt_one n)).ne'

omit [CharZero E] [IsAlgClosed E] in
theorem q_cast_sub (n : ℕ) : ((q n - 1 : ℕ) : E) = (q n : E) - 1 := by
  have hq1 : (1 : ℕ) ≤ q n := (q_gt_one n).le
  push_cast [Nat.cast_sub hq1]; ring

omit [IsAlgClosed E] in
/-- **`dim End(V)^(Z P) = h^2 (q-1)`.** -/
theorem endDim_centre (hn : 1 ≤ n) (ρ : Representation E (BorelGroup n) V)
    [ρ.IsIrreducible] (hZ : CentreActsNontrivially ρ) (hdim : finrank E V = D n) :
    finrank E (Representation.IntertwiningMap (centreRep ρ) (centreRep ρ)) =
      h n ^ 2 * (q n - 1) := by
  classical
  haveI : Invertible (Nat.card (Multiplicative (SuzukiField n)) : E) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos).ne')
  have hfr := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (centreRep ρ) (centreRep ρ)
  have hval : ∀ x ∈ ({1} : Finset (Multiplicative (SuzukiField n)))ᶜ,
      (centreRep ρ).character x * (centreRep ρ).character x⁻¹ = (h n : E) ^ 2 := by
    intro x hx
    have hx0 : Multiplicative.toAdd x ≠ 0 := by
      simp only [Finset.mem_compl, Finset.mem_singleton] at hx
      intro hc
      exact hx (by simpa using congrArg Multiplicative.ofAdd hc)
    have h1 : ρ.character (borelCentre n x) = -(h n : E) :=
      char_centre_value hn ρ hZ hdim (Multiplicative.toAdd x) hx0
    show ρ.character (borelCentre n x) * ρ.character (borelCentre n x⁻¹) = _
    rw [map_inv, borelCentre_inv, h1]
    ring
  have hsplit := Fintype.sum_eq_add_sum_compl (1 : Multiplicative (SuzukiField n))
    (fun x => (centreRep ρ).character x * (centreRep ρ).character x⁻¹)
  rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_compl,
    Finset.card_singleton, fintype_card_centre] at hsplit
  have hone : (centreRep ρ).character 1 *
      (centreRep ρ).character (1 : Multiplicative (SuzukiField n))⁻¹ = (D n : E) ^ 2 := by
    show ρ.character (borelCentre n 1) *
      ρ.character (borelCentre n (1 : Multiplicative (SuzukiField n))⁻¹) = _
    rw [inv_one, map_one, Representation.char_one, hdim]
    ring
  rw [hone] at hsplit
  rw [hsplit, card_multiplicative_suzukiField, nsmul_eq_mul, q_cast_sub, D_cast] at hfr
  have hfin : ((finrank E (Representation.IntertwiningMap (centreRep ρ) (centreRep ρ)) : ℕ) : E)
      = ((h n ^ 2 * (q n - 1) : ℕ) : E) := by
    have hq0 := q_cast_ne_zero (E := E) n
    rw [← hfr]
    push_cast [Nat.cast_sub (show (1:ℕ) ≤ q n from (q_gt_one n).le)]
    field_simp
    ring
  exact_mod_cast hfin

/-- **`dim End(V)^P = q - 1`.** -/
theorem endDim_wild (hn : 1 ≤ n) (ρ : Representation E (BorelGroup n) V)
    [ρ.IsIrreducible] (hZ : CentreActsNontrivially ρ) :
    finrank E (Representation.IntertwiningMap (wildRep ρ) (wildRep ρ)) = q n - 1 := by
  classical
  haveI : Invertible (Nat.card (BorelGroup n) : E) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos).ne')
  haveI : Invertible (Nat.card (TwoGroup n (SuzukiField n)) : E) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos).ne')
  have hB := Representation.char_orthonormal ρ ρ
  rw [if_pos ⟨Representation.Equiv.refl ρ⟩] at hB
  have hP := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (wildRep ρ) (wildRep ρ)
  have hsplit : ∑ g : BorelGroup n, ρ.character g * ρ.character g⁻¹ =
      ∑ x : TwoGroup n (SuzukiField n),
        (wildRep ρ).character x * (wildRep ρ).character x⁻¹ := by
    calc ∑ g : BorelGroup n, ρ.character g * ρ.character g⁻¹
        = ∑ p : TwoGroup n (SuzukiField n) × (SuzukiField n)ˣ,
            ρ.character (SemidirectProduct.inl p.1 * SemidirectProduct.inr p.2) *
              ρ.character (SemidirectProduct.inl p.1 * SemidirectProduct.inr p.2)⁻¹ := by
          refine Fintype.sum_equiv SemidirectProduct.equivProd _ _ fun g => ?_
          show ρ.character g * ρ.character g⁻¹ =
            ρ.character (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right) *
              ρ.character (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right)⁻¹
          rw [SemidirectProduct.inl_left_mul_inr_right]
      _ = ∑ x : TwoGroup n (SuzukiField n), ∑ t : (SuzukiField n)ˣ,
            ρ.character (SemidirectProduct.inl x * SemidirectProduct.inr t) *
              ρ.character (SemidirectProduct.inl x * SemidirectProduct.inr t)⁻¹ :=
          Fintype.sum_prod_type _
      _ = ∑ x : TwoGroup n (SuzukiField n),
            (wildRep ρ).character x * (wildRep ρ).character x⁻¹ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          refine (Finset.sum_eq_single (1 : (SuzukiField n)ˣ) (fun t _ ht => ?_)
            (fun hc => absurd (Finset.mem_univ _) hc)).trans ?_
          · rw [char_eq_zero_of_right_ne_one hn ρ hZ
              (SemidirectProduct.inl x * SemidirectProduct.inr t) (by simpa using ht), zero_mul]
          · rw [map_one, mul_one]
            show ρ.character (SemidirectProduct.inl x) *
              ρ.character (SemidirectProduct.inl x)⁻¹ = _
            rw [← map_inv]
            rfl
  rw [hsplit] at hB
  have hcardB : ((Nat.card (BorelGroup n) : ℕ) : E) = (q n : E) ^ 2 * ((q n : E) - 1) := by
    rw [borelGroup_card]
    push_cast [Nat.cast_sub (show (1:ℕ) ≤ q n from (q_gt_one n).le)]
    ring
  have hcardP : ((Nat.card (TwoGroup n (SuzukiField n)) : ℕ) : E) = (q n : E) ^ 2 := by
    rw [twoGroup_card]; push_cast; ring
  rw [hcardB] at hB
  rw [hcardP] at hP
  have hq0 := q_cast_ne_zero (E := E) n
  have hqm := q_cast_sub_one_ne_zero (E := E) n
  have hS : (∑ x : TwoGroup n (SuzukiField n),
      (wildRep ρ).character x * (wildRep ρ).character x⁻¹) =
      (q n : E) ^ 2 * ((q n : E) - 1) := by
    field_simp at hB
    linear_combination hB
  rw [hS] at hP
  have hfin : ((finrank E (Representation.IntertwiningMap (wildRep ρ) (wildRep ρ)) : ℕ) : E)
      = ((q n - 1 : ℕ) : E) := by
    rw [← hP, q_cast_sub]
    field_simp
  exact_mod_cast hfin

end Suzuki
