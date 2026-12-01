/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossRationalQuotient

/-! The rational intermediate extension k(X)^G ⊂ k(X)^B = k(t) has
degree q³ + 1. Both fields are the invariant fields already constructed
from the concrete matrix action. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

theorem reeBorelField_degree (n : ℕ) :
    Module.finrank (Base n) (embeddedField n) = borelOrder n := by
  rw [← IsGalois.card_aut_eq_finrank,
    ← Nat.card_congr (borelGaloisEquiv n).toEquiv, borelGroup_card]

theorem reeIntermediateField_degree (n : ℕ) :
    Module.finrank (reeInvariantInBase n) (Base n) = q n ^ 3 + 1 := by
  letI : Algebra (reeInvariantInBase n) (embeddedField n) :=
    ((algebraMap (Base n) (embeddedField n)).comp
      (algebraMap (reeInvariantInBase n) (Base n))).toAlgebra
  letI : IsScalarTower (reeInvariantInBase n) (Base n) (embeddedField n) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hfull : Module.finrank (reeInvariantInBase n) (embeddedField n) = reeOrder n := by
    refine (Algebra.finrank_eq_of_equiv_equiv (reeInvariantInBaseEquiv n).toRingEquiv
      (RingEquiv.refl (embeddedField n)) ?_).trans (reeInvariantField_degree n)
    ext x
    rfl
  have hpos : 0 < borelOrder n := by
    rw [← borelGroup_card]
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    Module.finrank (reeInvariantInBase n) (Base n) * borelOrder n =
        Module.finrank (reeInvariantInBase n) (embeddedField n) := by
      rw [← reeBorelField_degree]
      exact Module.finrank_mul_finrank (reeInvariantInBase n) (Base n) (embeddedField n)
    _ = (q n ^ 3 + 1) * borelOrder n := by rw [hfull, reeOrder_eq, mul_comm]

instance reeIntermediateField_finite (n : ℕ) :
    FiniteDimensional (reeInvariantInBase n) (Base n) :=
  FiniteDimensional.of_finrank_pos (by rw [reeIntermediateField_degree]; omega)

end Ree.RationalEquationField
