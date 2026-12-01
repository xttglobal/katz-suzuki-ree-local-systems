/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.EquationTower
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

/-! The constructed Ree equation field over the geometric Laurent base.
This supplies a finite Galois field with generators and equations. Its exact
degree, extending valuation, completeness and identification with the Gross
cover are separate tasks. -/

namespace Ree.LaurentTower

open CoordinateChange

abbrev Constants (n : ℕ) := AlgebraicClosure (GaloisField 3 (2 * n + 1))

abbrev Base (n : ℕ) := LaurentSeries (Constants n)

instance baseCharP (n : ℕ) : CharP (Base n) 3 :=
  charP_of_injective_ringHom (HahnSeries.C : Constants n →+* Base n).injective 3

/-- The inverse local parameter T, a single Laurent monomial of order -1. -/
noncomputable def quotient (n : ℕ) : Base n := HahnSeries.single (-1) 1

noncomputable abbrev Extension (n : ℕ) :=
  EquationTower.coordinateField (Base n) n (quotient n)

noncomputable abbrev coordinates (n : ℕ) : Coordinates (Extension n) :=
  EquationTower.coordinates (Base n) n (quotient n)

noncomputable abbrev pole (n : ℕ) : Extension n :=
  EquationTower.pole (Base n) n (quotient n)

theorem equations (n : ℕ) : IsSolution n (pole n) (coordinates n) :=
  EquationTower.solution (Base n) n (quotient n)

theorem quotient_equation (n : ℕ) :
    pole n ^ (q n - 1) = algebraMap (Base n) (Extension n) (quotient n) :=
  EquationTower.pole_pow (Base n) n (quotient n)

theorem generators (n : ℕ) :
    IntermediateField.adjoin (Base n)
      ({(coordinates n).R, (coordinates n).U, (coordinates n).V} : Set (Extension n)) = ⊤ :=
  EquationTower.coordinates_generate (Base n) n (quotient n)

noncomputable def finiteConstants (n : ℕ) : GaloisField 3 (2 * n + 1) →+* Base n :=
  (HahnSeries.C : Constants n →+* Base n).comp
    (algebraMap (GaloisField 3 (2 * n + 1)) (Constants n))

instance galois (n : ℕ) : IsGalois (Base n) (Extension n) := by
  letI : Fintype (GaloisField 3 (2 * n + 1)) := Fintype.ofFinite _
  apply EquationTower.isGalois (Base n) n (quotient n)
    (GaloisField 3 (2 * n + 1)) (finiteConstants n)
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 3 (2 * n + 1) (by omega)

theorem finite_galois (n : ℕ) :
    FiniteDimensional (Base n) (Extension n) ∧ IsGalois (Base n) (Extension n) :=
  ⟨inferInstance, inferInstance⟩

end Ree.LaurentTower
