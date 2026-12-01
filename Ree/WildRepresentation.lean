/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ChartCharacter
public import Ladic.MonomialIrreducible

@[expose] public noncomputable section

/-! # The degree-q Ree wild representation, constructed from its chart characters

The operator on functions on the residue field is
`(ρ(A,B,C) f)(x) = ψ(λ(C+2x^h B+x^(2h) A)) f(x+A)`.
The tower multiplication proves the cocycle identity. Its restriction to Q
is exactly the previously proved corrected chart character. Separating these
characters and translating coordinates proves irreducibility in characteristic
zero. This is finite-group representation theory, not a nearby-cycle comparison
or a representation of the full Ree group.
-/

namespace Ree

open ThreeGroup Representation Module

variable {k E : Type} [CommRing k] [CharP k 3] [Field E] (n : ℕ)

/-- The scalar primitive on the chart labelled by `x`. -/
def wildPhase (g : ThreeGroup n k) (x : k) : k :=
  g.C + 2 * x ^ h n * g.B + x ^ (2 * h n) * g.A

omit [CharP k 3] in
theorem wildPhase_one (x : k) : wildPhase n (1 : ThreeGroup n k) x = 0 := by
  simp [wildPhase]

theorem wildPhase_mul (g g' : ThreeGroup n k) (x : k) :
    wildPhase n (g * g') x = wildPhase n g x + wildPhase n g' (x + g.A) := by
  simp only [wildPhase, mul_A, mul_B, mul_C, pow_two_h, add_pow_h]
  ring

/-- The explicit wild operator. -/
def wildOperator (ψ : AddChar k E) (lam : k) (g : ThreeGroup n k) :
    (k → E) →ₗ[E] (k → E) where
  toFun f x := ψ (lam * wildPhase n g x) * f (x + g.A)
  map_add' f f' := by funext x; simp [mul_add]
  map_smul' c f := by funext x; simp [mul_left_comm]

/-- A representation of the concrete tower group. -/
def wildRepresentation (ψ : AddChar k E) (lam : k) :
    Representation E (ThreeGroup n k) (k → E) where
  toFun := wildOperator n ψ lam
  map_one' := by
    apply LinearMap.ext
    intro f
    funext x
    simp [wildOperator, wildPhase_one]
  map_mul' g g' := by
    apply LinearMap.ext
    intro f
    funext x
    simp [wildOperator, wildPhase_mul, mul_add, ψ.map_add_eq_mul, mul_assoc, add_assoc]

@[simp] theorem wildRepresentation_apply (ψ : AddChar k E) (lam : k)
    (g : ThreeGroup n k) (f : k → E) (x : k) :
    wildRepresentation n ψ lam g f x = ψ (lam * wildPhase n g x) * f (x + g.A) := rfl

/-- The restriction to Q is the chart character with the same label, with no twist. -/
theorem wildRepresentation_Q (ψ : AddChar k E) (lam : k)
    (g : Qsub n k) (f : k → E) (x : k) :
    wildRepresentation n ψ lam g f x = chartChar ψ n lam x g * f x := by
  simp [wildRepresentation_apply, wildPhase, mem_Qsub.mp g.2, chartChar_apply]

/-- Central translations act by the prescribed scalar. -/
theorem wildRepresentation_central (ψ : AddChar k E) (lam c : k) (f : k → E) :
    wildRepresentation n ψ lam (ThreeGroup.central c) f = ψ (lam * c) • f := by
  funext x
  simp [wildRepresentation_apply, wildPhase]

section FiniteField

variable {k : Type} [Field k] [CharP k 3] [Fintype k]
  (ψ : AddChar k E) (lam : k)

omit [Field k] [CharP k 3] in
/-- The representation has the field cardinality as its dimension. -/
theorem wildRepresentation_finrank : finrank E (k → E) = Fintype.card k := by simp

/-- Distinct chart labels have different Q eigencharacters. -/
theorem wildWeight_separates (hψ : ψ.IsPrimitive) (hlam : lam ≠ 0)
    (x y : k) (hxy : x ≠ y) :
    ∃ b : k, ψ (lam * (2 * x ^ h n * b)) ≠ ψ (lam * (2 * y ^ h n * b)) := by
  have hcoeff : lam * (2 * x ^ h n) ≠ lam * (2 * y ^ h n) := by
    intro heq
    apply hxy
    apply (powH_bijective n).injective
    exact mul_left_cancel₀ (by rw [two_eq_neg_one]; exact neg_ne_zero.mpr one_ne_zero)
      (mul_left_cancel₀ hlam heq)
  have hchar := (AddChar.to_mulShift_inj_of_isPrimitive hψ).ne hcoeff
  obtain ⟨b, hb⟩ := DFunLike.ne_iff.mp hchar
  exact ⟨b, by simpa [mul_assoc] using hb⟩

/-- The degree-q wild module is irreducible; all monomial hypotheses are proved. -/
theorem wildRepresentation_isIrreducible [CharZero E]
    (hψ : ψ.IsPrimitive) (hlam : lam ≠ 0) :
    (wildRepresentation n ψ lam).IsIrreducible := by
  classical
  letI : Finite (ThreeGroup n k) := Finite.of_equiv (k × k × k) ThreeGroup.equivProd.symm
  apply Ladic.monomial_isIrreducible (wildRepresentation n ψ lam)
    (fun b : k => ⟨0, b, 0⟩) (fun b x => ψ (lam * (2 * x ^ h n * b)))
  · intro b f x
    simp [wildRepresentation_apply, wildPhase]
  · exact wildWeight_separates n ψ lam hψ hlam
  · intro x y
    refine ⟨⟨y - x, 0, 0⟩, ψ (lam * (x ^ (2 * h n) * (y - x))),
      (ψ.val_isUnit _).ne_zero, ?_⟩
    intro f
    simp [wildRepresentation_apply, wildPhase]

/-- Over a field, nontriviality alone implies primitivity. -/
theorem wildRepresentation_isIrreducible_of_ne_one [CharZero E] (hψ : ψ ≠ 1) :
    (wildRepresentation n ψ 1).IsIrreducible :=
  wildRepresentation_isIrreducible n ψ 1 (AddChar.IsPrimitive.of_ne_one hψ) one_ne_zero

end FiniteField

/-- A primitive trace character on the Ree residue field, supplied by
Mathlib's finite-field construction in a cyclotomic coefficient extension. -/
noncomputable def reePrimitiveCharacter (n : ℕ) (E : Type) [Field E] [CharZero E] :
    AddChar.PrimitiveAddChar (ReeField n) E :=
  AddChar.FiniteField.primitiveChar (ReeField n) E
    (by simpa only [ringChar.eq_zero] using
      (CharP.ringChar_ne_zero_of_finite (ReeField n)).symm)

/-- Coefficients containing the values of the primitive trace character. -/
noncomputable abbrev ReeWildCoefficient (n : ℕ) (E : Type) [Field E] [CharZero E] :=
  CyclotomicField (reePrimitiveCharacter n E).n E

/-- The degree-q module exists over an explicit coefficient extension. -/
noncomputable def canonicalWildRepresentation (n : ℕ) (E : Type) [Field E] [CharZero E] :
    Representation (ReeWildCoefficient n E) (ThreeGroup n (ReeField n))
      (ReeField n → ReeWildCoefficient n E) :=
  wildRepresentation n (reePrimitiveCharacter n E).char 1

theorem canonicalWildRepresentation_irreducible (n : ℕ) (E : Type)
    [Field E] [CharZero E] : (canonicalWildRepresentation n E).IsIrreducible := by
  classical
  letI := Fintype.ofFinite (ReeField n)
  exact wildRepresentation_isIrreducible n (reePrimitiveCharacter n E).char 1
    (reePrimitiveCharacter n E).prim one_ne_zero

theorem canonicalWildRepresentation_finrank (n : ℕ) (E : Type)
    [Field E] [CharZero E] :
    finrank (ReeWildCoefficient n E) (ReeField n → ReeWildCoefficient n E) = q n := by
  classical
  letI := Fintype.ofFinite (ReeField n)
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, reeField_card]

theorem canonicalWildRepresentation_central_nontrivial (n : ℕ) (E : Type)
    [Field E] [CharZero E] :
    ∃ c : ReeField n, canonicalWildRepresentation n E (ThreeGroup.central c) ≠ 1 := by
  have hchar := (reePrimitiveCharacter n E).prim (a := 1) one_ne_zero
  obtain ⟨c, hc⟩ := DFunLike.ne_iff.mp hchar
  refine ⟨c, fun heq => hc ?_⟩
  have heval := congrArg (fun T : Module.End (ReeWildCoefficient n E)
    (ReeField n → ReeWildCoefficient n E) => T (fun _ => 1) 0) heq
  simpa [canonicalWildRepresentation, wildRepresentation_apply, wildPhase] using heval

end Ree
