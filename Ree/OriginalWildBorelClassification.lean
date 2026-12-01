/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.WildUniqueness
public import Ree.BorelUniqueness
public import Ree.BorelRestriction
public import Ree.CoefficientCharacter
public import Ree.MatrixSimple

/-! The finite representation statement for the Ree Borel group (the
paper, §1): uniqueness above each nontrivial central character, the
unique nontrivial central Borel constituent, and restriction of every
faithful degree-D representation of the Ree matrix group. -/
@[expose] public noncomputable section
namespace Ree
open Representation Module ThreeGroup
variable (n : ℕ) {E V : Type} [Field E] [CharZero E] [IsAlgClosed E]
  [Fintype (ReeField n)] [AddCommGroup V] [Module E V] [FiniteDimensional E V]

theorem originalWildNontrivialCentralCharacter_classification
    (χ : AddChar (ReeField n) E) (hχ : χ ≠ 1)
    (ρ : Representation E (ThreeGroup n (ReeField n)) V) [ρ.IsIrreducible]
    (hscalar : ∀ c v, ρ (central c) v = χ c • v) :
    (wildRepresentation n χ 1).IsIrreducible ∧
      (∀ c f, wildRepresentation n χ 1 (central c) f = χ c • f) ∧
      finrank E (ReeField n → E) = q n ∧
      Nonempty ((wildRepresentation n χ 1).Equiv ρ) ∧ finrank E V = q n := by
  have hp := AddChar.IsPrimitive.of_ne_one hχ
  have hcard : Fintype.card (ReeField n) = q n := by
    rw [Fintype.card_eq_nat_card, reeField_card]
  refine ⟨wildRepresentation_isIrreducible n χ 1 hp one_ne_zero, ?_, ?_,
    wildRepresentation_equiv_of_nontrivial_character n ρ χ hχ hscalar, ?_⟩
  · intro c f
    simpa only [one_mul] using wildRepresentation_central n χ 1 c f
  · simpa only [hcard] using wildRepresentation_finrank (E := E) (k := ReeField n)
  · rw [← hcard]
    exact wild_irreducible_finrank n χ 1 hp one_ne_zero ρ (by simpa using hscalar)

theorem originalBorelNontrivialCentralAction_classification
    (ρ : Representation E (BorelGroup n) V) [ρ.IsIrreducible]
    (hnt : ∃ c v, ρ (borelWild n (central c)) v ≠ v) :
    (borelRepresentation n (coefficientAddChar n E)).IsIrreducible ∧
      (∃ c f, borelRepresentation n (coefficientAddChar n E)
        (borelWild n (central c)) f ≠ f) ∧
      finrank E ((ReeField n)ˣ × ReeField n → E) = q n * (q n - 1) ∧
      Nonempty ((borelRepresentation n (coefficientAddChar n E)).Equiv ρ) ∧
      finrank E V = q n * (q n - 1) := by
  have hp := coefficientAddChar_isPrimitive n E
  exact ⟨borelRepresentation_isIrreducible n _ hp,
    borelRepresentation_central_nontrivial n _ hp, borelRepresentation_finrank n,
    borelRepresentation_equiv_of_irreducible n _ hp ρ hnt,
    borel_irreducible_finrank n _ hp ρ hnt⟩

theorem originalFaithfulDegreeDRee_borelRestriction (hn : 1 ≤ n)
    (ρ : Representation E (ReeMatrixGroup n) V) (hρ : Function.Injective ρ)
    (hdim : finrank E V = D n) :
    Nonempty (((borelQuadraticLine (E := E) n).prod
      (borelRepresentation n (coefficientAddChar n E))).Equiv
        (ρ.comp (matrixGroupBorel n))) := by
  letI : IsSimpleGroup (ReeMatrixGroup n) := matrixGroup_isSimple n hn
  exact borel_restriction_of_simple n (matrixGroupBorel n) (matrixGroupBorel_injective n)
    ρ hρ (coefficientAddChar n E) (coefficientAddChar_isPrimitive n E) hn hdim

end Ree
