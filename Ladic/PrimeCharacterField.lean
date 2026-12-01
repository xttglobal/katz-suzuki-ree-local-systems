/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Defs
import Ladic.PrimeCharacterFieldModel

/-! A small interface for the concrete finite ell-adic coefficient field.

The implementation is still the subfield of the algebraic closure of Q_ell generated
by the chosen prime-order character, checked in `PrimeCharacterFieldModel`. The
carrier and structures below are defined from that model. Keeping their bodies
private avoids importing algebraic-closure and spectral-norm constructions into every
geometric module. The carrier is exposed as a type, rather than an intermediate-field
subtype; finiteness and completeness remain proved public instances.
-/

public section
namespace Ladic
noncomputable section
variable (p : ℕ) [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]

def primeCoefficientField : Type := PrimeCharacterModel.primeCoefficientField p ℓ

@[no_expose] instance primeCoefficientField_normedField : NormedField (primeCoefficientField p ℓ) := by
  exact inferInstanceAs (NormedField (PrimeCharacterModel.primeCoefficientField p ℓ))

instance primeCoefficientField_charZero : CharZero (primeCoefficientField p ℓ) := by
  exact inferInstanceAs (CharZero (PrimeCharacterModel.primeCoefficientField p ℓ))

@[no_expose] instance primeCoefficientField_algebra : Algebra ℚ_[ℓ] (primeCoefficientField p ℓ) := by
  exact inferInstanceAs (Algebra ℚ_[ℓ] (PrimeCharacterModel.primeCoefficientField p ℓ))

@[no_expose] instance primeCoefficientField_normedAlgebra : NormedAlgebra ℚ_[ℓ] (primeCoefficientField p ℓ) := by
  exact inferInstanceAs (NormedAlgebra ℚ_[ℓ] (PrimeCharacterModel.primeCoefficientField p ℓ))

instance primeCoefficientField_finiteDimensional :
    FiniteDimensional ℚ_[ℓ] (primeCoefficientField p ℓ) :=
  PrimeCharacterModel.primeCoefficientField_finiteDimensional p ℓ

def primeCoefficientCharacter :
    Multiplicative (ZMod p) →* (primeCoefficientField p ℓ)ˣ :=
  PrimeCharacterModel.primeCoefficientCharacter p ℓ

theorem primeCoefficientCharacter_injective : Function.Injective (primeCoefficientCharacter p ℓ) :=
  PrimeCharacterModel.primeCoefficientCharacter_injective p ℓ

theorem primeCoefficientCharacter_ne_one {g : Multiplicative (ZMod p)} (hg : g ≠ 1) :
    primeCoefficientCharacter p ℓ g ≠ 1 := by
  intro h
  apply hg
  apply primeCoefficientCharacter_injective p ℓ
  simpa using h

instance primeCoefficientField_complete : CompleteSpace (primeCoefficientField p ℓ) :=
  PrimeCharacterModel.primeCoefficientField_complete p ℓ

end
end Ladic
