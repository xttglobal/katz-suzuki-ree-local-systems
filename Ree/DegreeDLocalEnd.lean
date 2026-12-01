/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.DegreeDLocalType

@[expose] public noncomputable section

/-! # Endomorphisms of the degree-D Borel restriction

Character pairing computes the local finite-group endomorphism dimension. An
application to geometric inertia additionally requires its quotient.
-/

namespace Ree

open Representation Module
open scoped Classical

variable (n : ℕ) {E : Type} [Field E] [CharZero E] [Fintype (ReeField n)]
  (ψ : AddChar (ReeField n) E) (hψ : ψ.IsPrimitive)

omit [CharZero E] in
theorem borelDegreeD_character_split (g : BorelGroup n) :
    (borelDegreeD n ψ).character g = (borelQuadraticLine (E := E) n).character g +
      (borelRepresentation n ψ).character g :=
  LinearMap.trace_prodMap' _ _

include hψ in
omit [CharZero E] in
theorem borel_character_pairing_quadratic [Fintype (BorelGroup n)] :
    ∑ g : BorelGroup n, (borelRepresentation n ψ).character g *
      (borelQuadraticLine (E := E) n).character g⁻¹ = 0 := by
  rw [borel_character_pairing n ψ hψ (borelQuadraticLine (E := E) n)]
  simp only [borelQuadraticLine_character, borelWild, SemidirectProduct.right_inl,
    Units.val_one, map_one, Int.cast_one, finrank_self,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Fintype.card_eq_nat_card, reeField_card]
  ring

include hψ in
omit [CharZero E] in
theorem borel_quadratic_character_pairing [Fintype (BorelGroup n)] :
    ∑ g : BorelGroup n, (borelQuadraticLine (E := E) n).character g *
      (borelRepresentation n ψ).character g⁻¹ = 0 := by
  have he : (∑ g : BorelGroup n, (borelQuadraticLine (E := E) n).character g *
      (borelRepresentation n ψ).character g⁻¹) =
      ∑ g : BorelGroup n, (borelRepresentation n ψ).character g *
        (borelQuadraticLine (E := E) n).character g⁻¹ := by
    apply Fintype.sum_equiv (Equiv.inv (BorelGroup n))
    intro g
    simp [mul_comm]
  rw [he, borel_character_pairing_quadratic n ψ hψ]

omit [CharZero E] in
theorem borelQuadraticLine_character_mul_inv (g : BorelGroup n) :
    (borelQuadraticLine (E := E) n).character g *
      (borelQuadraticLine (E := E) n).character g⁻¹ = 1 := by
  rw [borelQuadraticLine_character, borelQuadraticLine_character,
    ← Int.cast_mul, ← map_mul]
  simp

include hψ in
theorem borelDegreeD_end_finrank [IsAlgClosed E] :
    finrank E (IntertwiningMap (borelDegreeD n ψ) (borelDegreeD n ψ)) = 2 := by
  letI : Fintype (BorelGroup n) := Fintype.ofFinite _
  letI : Invertible (Nat.card (BorelGroup n) : E) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  letI := borelRepresentation_isIrreducible n ψ hψ
  have hw := card_inv_mul_sum_char_mul_char_eq_finrank
    (borelRepresentation n ψ) (borelRepresentation n ψ)
  rw [IsIrreducible.finrank_intertwiningMap_self] at hw
  have hd := card_inv_mul_sum_char_mul_char_eq_finrank (borelDegreeD n ψ) (borelDegreeD n ψ)
  simp_rw [borelDegreeD_character_split, add_mul, mul_add, Finset.sum_add_distrib] at hd
  rw [borel_character_pairing_quadratic n ψ hψ,
    borel_quadratic_character_pairing n ψ hψ] at hd
  simp_rw [borelQuadraticLine_character_mul_inv n] at hd
  have hc : (Nat.card (BorelGroup n) : E) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_eq_nat_card, add_zero, zero_add, mul_add, inv_mul_cancel₀ hc, hw,
    Nat.cast_one] at hd
  exact_mod_cast hd.symm

include hψ in
theorem borelDegreeD_equiv_end_finrank [IsAlgClosed E]
    {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (τ : Representation E (BorelGroup n) V) (e : (borelDegreeD n ψ).Equiv τ) :
    finrank E (IntertwiningMap τ τ) = 2 := by
  letI : Fintype (BorelGroup n) := Fintype.ofFinite _
  letI : Invertible (Nat.card (BorelGroup n) : E) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hd := card_inv_mul_sum_char_mul_char_eq_finrank (borelDegreeD n ψ) (borelDegreeD n ψ)
  rw [Representation.char_iso e, card_inv_mul_sum_char_mul_char_eq_finrank,
    borelDegreeD_end_finrank n ψ hψ] at hd
  exact_mod_cast hd

omit ψ hψ in
theorem degreeDRepresentation_borel_end_finrank (hn : 1 ≤ n) [IsAlgClosed E] :
    finrank E (IntertwiningMap (V := DegreeDConstituentV (E := E) n)
      (W := DegreeDConstituentV (E := E) n)
      ((degreeDRepresentation (E := E) n).comp (matrixGroupBorel n))
      ((degreeDRepresentation (E := E) n).comp (matrixGroupBorel n))) = 2 := by
  obtain ⟨e⟩ := degreeDRepresentation_borel n hn (coefficientAddChar n E)
    (coefficientAddChar_isPrimitive n E)
  exact borelDegreeD_equiv_end_finrank n _ (coefficientAddChar_isPrimitive n E)
    (V := DegreeDConstituentV (E := E) n) _ e

omit ψ hψ in
theorem matrixDegreeDRep_borel_end_finrank (hn : 1 ≤ n) [IsAlgClosed E] :
    finrank E (IntertwiningMap
      ((Ladic.matrixRepresentation (matrixDegreeDRep (E := E) n)).comp (matrixGroupBorel n))
      ((Ladic.matrixRepresentation (matrixDegreeDRep (E := E) n)).comp (matrixGroupBorel n))) = 2 := by
  obtain ⟨e⟩ := matrixDegreeDRep_borel n hn (coefficientAddChar n E)
    (coefficientAddChar_isPrimitive n E)
  exact borelDegreeD_equiv_end_finrank n _ (coefficientAddChar_isPrimitive n E) _ e

omit ψ hψ in
theorem matrixDegreeDRep_borel_hom_invariants_finrank (hn : 1 ≤ n) [IsAlgClosed E] :
    finrank E (Representation.invariants (Representation.linHom
      ((Ladic.matrixRepresentation (matrixDegreeDRep (E := E) n)).comp (matrixGroupBorel n))
      ((Ladic.matrixRepresentation (matrixDegreeDRep (E := E) n)).comp (matrixGroupBorel n)))) = 2 := by
  rw [(Representation.invariantsEquivIntertwiningMap _ _).finrank_eq]
  exact matrixDegreeDRep_borel_end_finrank n hn

end Ree
