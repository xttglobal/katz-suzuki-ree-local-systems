/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.WildCharacter

@[expose] public noncomputable section

/-! # Uniqueness of the wild module over a nontrivial central character

The computed character and the standard character inner-product formula give
`q * dim Hom(L, V) = dim V` for any module on which the centre has L's scalar
character. For irreducible V this Hom space is nonzero, so Schur gives an
equivalence with the constructed L. No character table is assumed.
-/

namespace Ree

open ThreeGroup Representation Module
open scoped Classical

variable {k E V : Type} [Field k] [CharP k 3] [Fintype k] [Field E] [CharZero E]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  (n : ℕ) (ψ : AddChar k E) (lam : k)
  (hψ : ψ.IsPrimitive) (hlam : lam ≠ 0)
  (τ : Representation E (ThreeGroup n k) V)
  (hcentral : ∀ c v, τ (ThreeGroup.central c) v = ψ (lam * c) • v)

include hcentral in
omit [Fintype k] [CharZero E] in
theorem character_central_of_scalar (c : k) :
    τ.character (ThreeGroup.central c) = (finrank E V : E) * ψ (lam * c) := by
  have hmap : τ (ThreeGroup.central c) = ψ (lam * c) • (1 : Module.End E V) :=
    LinearMap.ext (hcentral c)
  simp [Representation.character, hmap, mul_comm]

include hψ hlam hcentral in
omit [CharZero E] in
theorem wild_character_pairing [Fintype (ThreeGroup n k)] :
    ∑ g : ThreeGroup n k, (wildRepresentation n ψ lam).character g * τ.character g⁻¹ =
      (Fintype.card k : E) ^ 2 * (finrank E V : E) := by
  have hpoint (g : ThreeGroup n k) :
      (wildRepresentation n ψ lam).character g * τ.character g⁻¹ =
        if g.A = 0 ∧ g.B = 0 then (Fintype.card k : E) * (finrank E V : E) else 0 := by
    rw [wildRepresentation_character n ψ lam hψ hlam]
    by_cases hg : g.A = 0 ∧ g.B = 0
    · rw [if_pos hg, if_pos hg]
      have hi : g⁻¹ = (ThreeGroup.central (-g.C) : ThreeGroup n k) := by
        ext <;> simp [hg.1, hg.2, ThreeGroup.central]
      rw [hi, character_central_of_scalar n ψ lam τ hcentral]
      have hc : ψ (lam * g.C) * ψ (lam * (-g.C)) = 1 := by
        rw [← ψ.map_add_eq_mul]
        simp
      calc
        _ = (Fintype.card k : E) * (finrank E V : E) *
            (ψ (lam * g.C) * ψ (lam * (-g.C))) := by ring
        _ = _ := by rw [hc, mul_one]
    · simp [hg]
  simp_rw [hpoint]
  calc
    _ = ∑ p : k × k × k, if p.1 = 0 ∧ p.2.1 = 0 then
          (Fintype.card k : E) * (finrank E V : E) else 0 :=
      Fintype.sum_equiv ThreeGroup.equivProd _ _ (fun g => rfl)
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : k)]
      · simp
        ring
      · intro a _ ha
        simp [ha]
      · simp

include hψ hlam hcentral in
/-- Every representation with this scalar central character has dimension
a multiple of q; the multiplicity is the equivariant Hom dimension. -/
theorem wild_intertwining_finrank_mul :
    Fintype.card k * finrank E (IntertwiningMap (wildRepresentation n ψ lam) τ) =
      finrank E V := by
  letI : Fintype (ThreeGroup n k) :=
    Fintype.ofEquiv (k × k × k) ThreeGroup.equivProd.symm
  letI : Invertible (Nat.card (ThreeGroup n k) : E) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos).ne')
  have hcount : Nat.card (ThreeGroup n k) = Fintype.card k ^ 3 := by
    rw [ThreeGroup.card, Nat.card_eq_fintype_card]
  have hp := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    (wildRepresentation n ψ lam) τ
  have hp' := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    τ (wildRepresentation n ψ lam)
  have hreverse : finrank E (IntertwiningMap τ (wildRepresentation n ψ lam)) =
      finrank E (IntertwiningMap (wildRepresentation n ψ lam) τ) := by
    have hsum : (∑ g : ThreeGroup n k,
        (wildRepresentation n ψ lam).character g * τ.character g⁻¹) =
        ∑ g : ThreeGroup n k, τ.character g * (wildRepresentation n ψ lam).character g⁻¹ := by
      simpa [mul_comm] using
        Fintype.sum_equiv (Equiv.inv (ThreeGroup n k))
          (fun g => (wildRepresentation n ψ lam).character g * τ.character g⁻¹)
          (fun g => τ.character g * (wildRepresentation n ψ lam).character g⁻¹)
          (fun g => by simp [mul_comm])
    rw [hsum, hp] at hp'
    exact_mod_cast hp'.symm
  rw [wild_character_pairing n ψ lam hψ hlam τ hcentral, hcount, hreverse] at hp'
  have hq : (Fintype.card k : E) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hf : (Fintype.card k : E) *
      (finrank E (IntertwiningMap (wildRepresentation n ψ lam) τ) : E) =
      (finrank E V : E) := by
    push_cast at hp'
    field_simp at hp'
    exact hp'.symm
  exact_mod_cast hf

include hψ hlam hcentral in
/-- An irreducible module with the prescribed central scalar is equivalent
to the explicitly constructed degree-q module. -/
theorem wildRepresentation_equiv_of_irreducible [τ.IsIrreducible] :
    Nonempty ((wildRepresentation n ψ lam).Equiv τ) := by
  letI : (wildRepresentation n ψ lam).IsIrreducible :=
    wildRepresentation_isIrreducible n ψ lam hψ hlam
  letI : Nontrivial τ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra E (ThreeGroup n k)) τ.asModule
  letI : Nontrivial V := τ.asModuleEquiv.symm.toEquiv.nontrivial
  have hdim := wild_intertwining_finrank_mul n ψ lam hψ hlam τ hcentral
  have hpositive : 0 < finrank E (IntertwiningMap (wildRepresentation n ψ lam) τ) := by
    have hv : 0 < finrank E V := Module.finrank_pos
    nlinarith
  letI : Nontrivial (IntertwiningMap (wildRepresentation n ψ lam) τ) :=
    Module.nontrivial_of_finrank_pos hpositive
  obtain ⟨f, hf⟩ := exists_ne (0 : IntertwiningMap (wildRepresentation n ψ lam) τ)
  exact ⟨f.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf)⟩

include hψ hlam hcentral in
/-- In particular, every irreducible module with this central character has
dimension q; the dimension is a conclusion. -/
theorem wild_irreducible_finrank [τ.IsIrreducible] : finrank E V = Fintype.card k := by
  obtain ⟨e⟩ := wildRepresentation_equiv_of_irreducible n ψ lam hψ hlam τ hcentral
  rw [← e.toLinearEquiv.finrank_eq]
  simp

/-- This classification applies to any specified nontrivial additive central
character; primitivity is proved, not an additional input. -/
theorem wildRepresentation_equiv_of_nontrivial_character
    (χ : AddChar k E) (hχ : χ ≠ 1) [τ.IsIrreducible]
    (hscalar : ∀ c v, τ (ThreeGroup.central c) v = χ c • v) :
    Nonempty ((wildRepresentation n χ 1).Equiv τ) :=
  wildRepresentation_equiv_of_irreducible n χ 1
    (AddChar.IsPrimitive.of_ne_one hχ) one_ne_zero τ (by simpa using hscalar)

end Ree
