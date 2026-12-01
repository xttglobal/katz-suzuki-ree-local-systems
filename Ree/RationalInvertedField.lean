/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalInvolutionBase

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CoordinateChange

/-- A separate type carries the new rational-base embedding. Its field
and constant-field operations are the original ones. -/
def InvertedField (n : ℕ) := embeddedField n

instance invertedFieldField (n : ℕ) : Field (InvertedField n) :=
  inferInstanceAs (Field (embeddedField n))

instance invertedFieldCharP (n : ℕ) : CharP (InvertedField n) 3 :=
  inferInstanceAs (CharP (embeddedField n) 3)

instance invertedFieldConstants (n : ℕ) : Algebra (LaurentTower.Constants n) (InvertedField n) :=
  inferInstanceAs (Algebra (LaurentTower.Constants n) (embeddedField n))

instance invertedFieldBase (n : ℕ) : Algebra (Base n) (InvertedField n) :=
  (invertedBaseEmbedding n).toRingHom.toAlgebra

instance invertedFieldScalarTower (n : ℕ) :
    IsScalarTower (LaurentTower.Constants n) (Base n) (InvertedField n) := by
  apply IsScalarTower.of_algebraMap_eq'
  apply RingHom.ext
  intro a
  exact ((invertedBaseEmbedding n).commutes a).symm

def invertedFieldCoordinates (n : ℕ) : Coordinates (InvertedField n) := invertedCoordinates n

def invertedFieldPole (n : ℕ) : InvertedField n := invertedPole n

theorem invertedField_solution (n : ℕ) :
    IsSolution n (invertedFieldPole n) (invertedFieldCoordinates n) :=
  invertedCoordinates_solution n

theorem invertedField_quotient (n : ℕ) :
    invertedFieldPole n ^ (q n - 1) = algebraMap (Base n) (InvertedField n) (quotient n) :=
  (invertedBaseEmbedding_quotient n).symm

theorem invertedField_generators (n : ℕ) :
    IntermediateField.adjoin (Base n)
      ({(invertedFieldCoordinates n).R, (invertedFieldCoordinates n).U,
        (invertedFieldCoordinates n).V} : Set (InvertedField n)) = ⊤ := by
  apply IntermediateField.adjoin_eq_top_of_adjoin_eq_top (LaurentTower.Constants n)
  exact invertedCoordinates_generate_constants n

theorem invertedField_isomorphic (n : ℕ) :
    Nonempty (embeddedField n ≃ₐ[Base n] InvertedField n) := by
  letI : Fintype (GaloisField 3 (2 * n + 1)) := Fintype.ofFinite _
  apply generating_towers_isomorphic (Base n) n (quotient n)
    (pole n) (invertedFieldPole n) (coordinates n) (invertedFieldCoordinates n)
    (equations n) (invertedField_solution n) (quotient_equation n)
    (invertedField_quotient n) (generators n) (invertedField_generators n)
    (GaloisField 3 (2 * n + 1)) (finiteConstants n)
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 3 (2 * n + 1) (by omega)

def invertedFieldEquiv (n : ℕ) : embeddedField n ≃ₐ[Base n] InvertedField n :=
  Classical.choice (invertedField_isomorphic n)

/-- Forget the changed rational-base structure, retaining the constants. -/
def invertedFieldUnderlying (n : ℕ) : InvertedField n ≃ₐ[LaurentTower.Constants n] embeddedField n :=
  AlgEquiv.refl

end Ree.RationalEquationField
