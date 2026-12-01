/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateQuotientEtale
public import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! The numerator and denominator of the intermediate quotient
coordinate have maximum degree q³+1. The coordinate generates the full
invariant field inside the Borel rational field. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open IntermediateField

def reeIntermediateCoordinate (n : ℕ) : Base n :=
  reeIntermediateFieldEmbedding n RatFunc.X

theorem reeIntermediateCoordinate_eq_generator (n : ℕ) :
    reeIntermediateCoordinate n = RatFunc.Luroth.generator (reeInvariantInBase n) := by
  change ((RatFunc.Luroth.algEquiv (reeInvariantInBase_ne_bot n)) RatFunc.X : Base n) = _
  rw [RatFunc.Luroth.algEquiv_X]

theorem reeIntermediateCoordinate_adjoin (n : ℕ) :
    (LaurentTower.Constants n)⟮reeIntermediateCoordinate n⟯ = reeInvariantInBase n := by
  rw [reeIntermediateCoordinate_eq_generator]
  exact RatFunc.Luroth.eq_adjoin_generator.symm

theorem reeIntermediateCoordinate_nonconstant (n : ℕ) :
    ¬ ∃ c, reeIntermediateCoordinate n = RatFunc.C c := by
  rintro ⟨c, hc⟩
  apply reeInvariantInBase_ne_bot n
  rw [← reeIntermediateCoordinate_adjoin, hc]
  exact adjoin_simple_eq_bot_iff.mpr ⟨c, rfl⟩

theorem reeIntermediateCoordinate_degree (n : ℕ) :
    max (reeIntermediateCoordinate n).num.natDegree
      (reeIntermediateCoordinate n).denom.natDegree = q n^3 + 1 := by
  rw [← RatFunc.finrank_eq_max_natDegree, reeIntermediateCoordinate_adjoin]
  exact reeIntermediateField_degree n

instance reeIntermediateCoordinate_separable (n : ℕ) :
    Algebra.IsSeparable (LaurentTower.Constants n)⟮reeIntermediateCoordinate n⟯ (Base n) := by
  rw [reeIntermediateCoordinate_adjoin]
  infer_instance

end Ree.RationalEquationField
