/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BorelCharacter
public import Ree.BorelCentral

@[expose] public noncomputable section

/-! # Uniqueness of the Borel module with nontrivial central action

A character pairing computes the multiplicity in terms of central invariants.
For an irreducible target with nontrivial central action it is positive, so
Schur identifies the target with the explicitly constructed Borel module.
-/

namespace Ree

open Representation ThreeGroup Module
open scoped Classical

variable (n : ℕ)

variable {E : Type} [Field E] [Fintype (ReeField n)]

/-- Sum a function supported on central wild translations. -/
theorem sum_borel_central [Fintype (BorelGroup n)] (f : ReeField n → E) :
    (∑ g : BorelGroup n,
      if g.right = 1 ∧ g.left.A = 0 ∧ g.left.B = 0 then f g.left.C else 0) = ∑ c, f c := by
  letI : Fintype (ThreeGroup n (ReeField n)) :=
    Fintype.ofEquiv (ReeField n × ReeField n × ReeField n) ThreeGroup.equivProd.symm
  calc
    _ = ∑ z : ThreeGroup n (ReeField n) × (ReeField n)ˣ,
        if z.2 = 1 ∧ z.1.A = 0 ∧ z.1.B = 0 then f z.1.C else 0 :=
      Fintype.sum_equiv SemidirectProduct.equivProd _ _ (fun g => rfl)
    _ = ∑ p : ThreeGroup n (ReeField n),
        if p.A = 0 ∧ p.B = 0 then f p.C else 0 := by
      simp [Fintype.sum_prod_type, ite_and]
    _ = ∑ z : ReeField n × ReeField n × ReeField n,
        if z.1 = 0 ∧ z.2.1 = 0 then f z.2.2 else 0 :=
      Fintype.sum_equiv ThreeGroup.equivProd _ _ (fun g => rfl)
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : ReeField n)]
      · simp
      · intro a _ ha
        simp [ha]
      · simp

variable [CharZero E] {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  (ψ : AddChar (ReeField n) E) (hψ : ψ.IsPrimitive)
  (τ : Representation E (BorelGroup n) V)

include hψ in
omit [CharZero E] in
theorem borel_character_pairing [Fintype (BorelGroup n)] :
    ∑ g : BorelGroup n, (borelRepresentation n ψ).character g * τ.character g⁻¹ =
      (q n : E)^2 * (finrank E V : E) -
        (q n : E) * ∑ c : ReeField n, τ.character (borelWild n (central c)) := by
  have hpoint (g : BorelGroup n) :
      (borelRepresentation n ψ).character g * τ.character g⁻¹ =
        if g.right = 1 ∧ g.left.A = 0 ∧ g.left.B = 0 then
          ((if g.left.C = 0 then (q n : E)^2 else 0) - (q n : E)) *
            τ.character (borelWild n (central (-g.left.C))) else 0 := by
    rw [borelRepresentation_character n ψ hψ]
    by_cases hg : g.right = 1 ∧ g.left.A = 0 ∧ g.left.B = 0
    · rw [if_pos hg, if_pos hg]
      have hi : g⁻¹ = borelWild n (central (-g.left.C)) := by
        have he : g = borelWild n (central g.left.C) := by
          apply SemidirectProduct.ext
          · exact ThreeGroup.ext hg.2.1 hg.2.2 rfl
          · exact hg.1
        rw [he, ← map_inv]
        congr 1
        ext <;> simp [borelWild]
      rw [hi]
      split_ifs <;> ring
    · simp [hg]
  simp_rw [hpoint]
  rw [sum_borel_central n (fun c =>
    ((if c = 0 then (q n : E)^2 else 0) - (q n : E)) *
      τ.character (borelWild n (central (-c))))]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hneg : (∑ c : ReeField n, τ.character (borelWild n (central (-c)))) =
      ∑ c : ReeField n, τ.character (borelWild n (central c)) :=
    Fintype.sum_equiv (Equiv.neg (ReeField n)) _ _ (fun c => rfl)
  rw [← Finset.mul_sum, hneg]
  congr 1
  have hc0 : borelWild n (central (0 : ReeField n)) = 1 := rfl
  simp [ite_mul, hc0]

include hψ in
/-- Multiplicity plus central invariants accounts for the entire dimension. -/
theorem borel_intertwining_finrank_mul_add :
    q n * (q n-1) * finrank E (IntertwiningMap τ (borelRepresentation n ψ)) +
      finrank E (Representation.invariants (τ.comp (borelCentral n))) = finrank E V := by
  classical
  letI : Fintype (BorelGroup n) := Fintype.ofFinite _
  letI : Invertible (Nat.card (BorelGroup n) : E) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  letI : Invertible (Nat.card (Multiplicative (ReeField n)) : E) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hq : (q n : E) ≠ 0 := Nat.cast_ne_zero.mpr (q_pos n).ne'
  have hq1 : (q n : E)-1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (q_gt_one n).ne')
  have hz := Representation.card_inv_mul_sum_char_eq_finrank (τ.comp (borelCentral n))
  have hcardz : Nat.card (Multiplicative (ReeField n)) = q n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      Fintype.card_eq_nat_card, reeField_card]
  rw [hcardz] at hz
  have hsumz : (∑ c : ReeField n, τ.character (borelWild n (central c))) =
      (q n : E) * (finrank E (Representation.invariants (τ.comp (borelCentral n))) : E) := by
    have heq : (∑ z : Multiplicative (ReeField n),
        Representation.character (τ.comp (borelCentral n)) z) =
        ∑ c : ReeField n, τ.character (borelWild n (central c)) :=
      Fintype.sum_equiv Multiplicative.toAdd _ _ (fun c => rfl)
    rw [heq] at hz
    field_simp at hz
    exact hz
  have hp := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    τ (borelRepresentation n ψ)
  rw [borel_character_pairing n ψ hψ τ, borelGroup_card, borelOrder, hsumz] at hp
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (q_pos n), Nat.cast_one] at hp
  field_simp at hp
  have hf : (q n : E) * ((q n : E)-1) *
      (finrank E (IntertwiningMap τ (borelRepresentation n ψ)) : E) +
      (finrank E (Representation.invariants (τ.comp (borelCentral n))) : E) =
      (finrank E V : E) := by
    linear_combination -hp
  apply Nat.cast_injective (R := E)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (q_pos n), Nat.cast_one] using hf

include hψ in
/-- Every irreducible Borel representation with nontrivial central action is
isomorphic to the explicit degree-q(q-1) module. -/
theorem borelRepresentation_equiv_of_irreducible [τ.IsIrreducible]
    (hnt : ∃ c v, τ (borelWild n (central c)) v ≠ v) :
    Nonempty ((borelRepresentation n ψ).Equiv τ) := by
  letI : (borelRepresentation n ψ).IsIrreducible :=
    borelRepresentation_isIrreducible n ψ hψ
  have hproper : Representation.invariants (τ.comp (borelCentral n)) ≠ ⊤ := by
    obtain ⟨c,v,hv⟩ := hnt
    intro heq
    have hmem : v ∈ Representation.invariants (τ.comp (borelCentral n)) := by
      rw [heq]; trivial
    exact hv ((Representation.mem_invariants _ v).mp hmem (Multiplicative.ofAdd c))
  have hlt := Submodule.finrank_lt hproper
  have hdim := borel_intertwining_finrank_mul_add n ψ hψ τ
  have hpositive : 0 < finrank E (IntertwiningMap τ (borelRepresentation n ψ)) := by
    by_contra hzero
    have hz : finrank E (IntertwiningMap τ (borelRepresentation n ψ)) = 0 := by omega
    rw [hz, mul_zero, zero_add] at hdim
    omega
  letI : Nontrivial (IntertwiningMap τ (borelRepresentation n ψ)) :=
    Module.nontrivial_of_finrank_pos hpositive
  obtain ⟨f,hf⟩ := exists_ne (0 : IntertwiningMap τ (borelRepresentation n ψ))
  exact ⟨(f.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf)).symm⟩

include hψ in
theorem borel_irreducible_finrank [τ.IsIrreducible]
    (hnt : ∃ c v, τ (borelWild n (central c)) v ≠ v) :
    finrank E V = q n * (q n-1) := by
  obtain ⟨e⟩ := borelRepresentation_equiv_of_irreducible n ψ hψ τ hnt
  rw [← e.toLinearEquiv.finrank_eq]
  exact borelRepresentation_finrank n

end Ree
