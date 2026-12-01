/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalResidue
public import Ladic.RationalGenerators
public import Mathlib.RingTheory.Valuation.IsTrivialOn

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CoordinateChange

instance constantAlgebra (n : ℕ) : Algebra (LaurentTower.Constants n) (embeddedField n) :=
  (geometricConstants n).toAlgebra

instance constantScalarTower (n : ℕ) :
    IsScalarTower (LaurentTower.Constants n) (Base n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance valuation_trivial_constants (n : ℕ) :
    (valuation n).IsTrivialOn (LaurentTower.Constants n) where
  eq_one a ha := by
    change valuation n (geometricConstants n a) = 1
    apply le_antisymm (geometricConstants_integral n a)
    have hpos : 0 < valuation n (geometricConstants n a) :=
      lt_of_le_of_ne zero_le (Ne.symm ((map_ne_zero _).mpr
        ((map_ne_zero _).mpr ha)))
    apply (inv_le_one₀ hpos).mp
    have hi := geometricConstants_integral n a⁻¹
    simpa only [map_inv₀] using hi

theorem coordinates_generate_constants (n : ℕ) :
    IntermediateField.adjoin (LaurentTower.Constants n)
      ({(coordinates n).R, (coordinates n).U, (coordinates n).V} : Set (embeddedField n)) = ⊤ := by
  apply Ladic.adjoin_top_of_ratFunc_generators (LaurentTower.Constants n) (embeddedField n)
    _ (generators n)
  let J := IntermediateField.adjoin (LaurentTower.Constants n)
    ({(coordinates n).R, (coordinates n).U, (coordinates n).V} : Set (embeddedField n))
  have hR : (coordinates n).R ∈ J := IntermediateField.subset_adjoin _ _ (by simp)
  have hS : pole n ∈ J := by
    change (coordinates n).R ^ q n - (coordinates n).R ∈ J
    exact J.sub_mem (J.toSubfield.pow_mem hR (q n)) hR
  have he : algebraMap (Base n) (embeddedField n) RatFunc.X =
      (pole n ^ (q n - 1))⁻¹ := by
    rw [quotient_equation, quotient, map_inv₀, inv_inv]
  rw [he]
  exact J.inv_mem (J.toSubfield.pow_mem hS (q n - 1))

theorem uniformizer_ne_zero (n : ℕ) : uniformizer n ≠ 0 := by
  intro he
  apply LaurentTower.uniformizer_ne_zero n
  exact congrArg (fun x : embeddedField n => (x : LaurentTower.Extension n)) he

theorem uniformizer_transcendental (n : ℕ) :
    Transcendental (LaurentTower.Constants n) (uniformizer n) :=
  Valuation.transcendental_of_ne_one (LaurentTower.Constants n)
    (v := valuation n) (uniformizer n) (uniformizer_ne_zero n)
    (uniformizer_value_lt_one n).ne

end Ree.RationalEquationField
