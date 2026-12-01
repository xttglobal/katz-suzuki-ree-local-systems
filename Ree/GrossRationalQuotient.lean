/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossInvariantField
public import Mathlib.FieldTheory.RatFunc.Luroth

@[expose] public noncomputable section

/-! The quotient function field for the full concrete Ree action is rational.

The Borel fixed field is the `Base n = k(t)`. Every full-group invariant
therefore lies in k(t). Artin's theorem rules out the constant subfield, and
Lüroth's theorem supplies the rational parametrization. The argument derives
rationality from the concrete action, rather than importing it from the
Gross/Lusztig description.

This is the function-field part of Gross §1, Corollary (b). It does not prove
that precisely two geometric branch points occur, or identify their inertia.
Artin and Lüroth are classical results.
-/

namespace Ree.RationalEquationField

/-- The invariant field, viewed inside the known rational Borel base. -/
def reeInvariantInBase (n : ℕ) : IntermediateField (LaurentTower.Constants n) (Base n) :=
  (reeInvariantField n).comap
    (IsScalarTower.toAlgHom (LaurentTower.Constants n) (Base n) (embeddedField n))

/-- Inclusion of the invariant field inside the rational Borel base into the
original equation field, with codomain restricted to the full invariants. -/
def reeInvariantInBaseHom (n : ℕ) :
    reeInvariantInBase n →ₐ[LaurentTower.Constants n] reeInvariantField n where
  toFun x := ⟨algebraMap (Base n) (embeddedField n) x.val, x.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  commutes' c := Subtype.ext
    (IsScalarTower.algebraMap_apply (LaurentTower.Constants n) (Base n) (embeddedField n) c).symm

theorem reeInvariantInBaseHom_surjective (n : ℕ) :
    Function.Surjective (reeInvariantInBaseHom n) := by
  intro x
  obtain ⟨y, hy⟩ := reeInvariantField_mem_base n x
  have hym : y ∈ reeInvariantInBase n := by
    change algebraMap (Base n) (embeddedField n) y ∈ reeInvariantField n
    rw [hy]
    exact x.property
  exact ⟨⟨y, hym⟩, Subtype.ext hy⟩

def reeInvariantInBaseEquiv (n : ℕ) :
    reeInvariantInBase n ≃ₐ[LaurentTower.Constants n] reeInvariantField n :=
  AlgEquiv.ofBijective (reeInvariantInBaseHom n)
    ⟨(reeInvariantInBaseHom n).injective, reeInvariantInBaseHom_surjective n⟩

theorem reeInvariantInBase_ne_bot (n : ℕ) : reeInvariantInBase n ≠ ⊥ := by
  intro he
  apply reeInvariantField_ne_bot n
  apply le_antisymm ?_ bot_le
  intro x hx
  obtain ⟨y, hy⟩ := reeInvariantField_mem_base n ⟨x, hx⟩
  have hym : y ∈ reeInvariantInBase n := by
    change algebraMap (Base n) (embeddedField n) y ∈ reeInvariantField n
    rw [hy]
    exact hx
  rw [he] at hym
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hym
  apply IntermediateField.mem_bot.mpr
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply (LaurentTower.Constants n) (Base n)
    (embeddedField n), hc, hy]

/-- The full Ree quotient has a rational function field over the
algebraically closed constant field. -/
def reeInvariantRationalEquiv (n : ℕ) :
    RatFunc (LaurentTower.Constants n) ≃ₐ[LaurentTower.Constants n] reeInvariantField n :=
  (RatFunc.Luroth.algEquiv (reeInvariantInBase_ne_bot n)).trans (reeInvariantInBaseEquiv n)

/-- A concrete choice of quotient coordinate, obtained by Lüroth's theorem. -/
def reeQuotientCoordinate (n : ℕ) : reeInvariantField n :=
  reeInvariantRationalEquiv n RatFunc.X

theorem reeQuotientCoordinate_transcendental (n : ℕ) :
    Transcendental (LaurentTower.Constants n) (reeQuotientCoordinate n) := by
  intro h
  apply RatFunc.transcendental_X (K := LaurentTower.Constants n)
  exact (isAlgebraic_algHom_iff (reeInvariantRationalEquiv n).toAlgHom
    (reeInvariantRationalEquiv n).injective).mp h

end Ree.RationalEquationField
