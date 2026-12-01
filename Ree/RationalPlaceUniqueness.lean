/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalInertia
public import Ladic.StableValuationUniqueness

@[expose] public section

/-! The rational equation field has exactly one valuation ring above the
place t=0 of its rational quotient base, defined by the Laurent embedding.
This is a place of a function field; a projective curve is not constructed. -/

namespace Ree.RationalEquationField

open scoped WithZero

noncomputable def baseValuation (n : ℕ) : Valuation (Base n) ℤᵐ⁰ :=
  (LaurentTower.baseValuation n).comap (algebraMap (Base n) (LaurentTower.Base n))

noncomputable def baseValuationRing (n : ℕ) : ValuationSubring (Base n) :=
  (baseValuation n).valuationSubring

theorem valuationRing_restrict (n : ℕ) :
    (valuationRing n).comap (algebraMap (Base n) (embeddedField n)) = baseValuationRing n := by
  ext x
  change LaurentTower.valuation n (algebraMap (Base n) (LaurentTower.Extension n) x) ≤ 1 ↔
    LaurentTower.baseValuation n (algebraMap (Base n) (LaurentTower.Base n) x) ≤ 1
  rw [IsScalarTower.algebraMap_apply (Base n) (LaurentTower.Base n) (LaurentTower.Extension n)]
  exact Valuation.HasExtension.val_map_le_one_iff
    (LaurentTower.baseValuation n) (LaurentTower.valuation n) _

theorem quotient_not_mem_baseValuationRing (n : ℕ) : quotient n ∉ baseValuationRing n := by
  change ¬ LaurentTower.baseValuation n
    (algebraMap (Base n) (LaurentTower.Base n) (quotient n)) ≤ 1
  rw [quotient_to_laurent]
  exact not_le_of_gt (LaurentTower.base_quotient_gt_one n)

theorem valuationRing_unique (n : ℕ) (C : ValuationSubring (embeddedField n))
    (hC : C.comap (algebraMap (Base n) (embeddedField n)) = baseValuationRing n) :
    C = valuationRing n := by
  apply Ladic.stable_valuation_unique (Base n) (valuationRing n) C
    (decompositionSubgroup_eq_top n) (hC.trans (valuationRing_restrict n).symm)
  intro ht
  apply quotient_not_mem_baseValuationRing n
  rw [← hC, ht]
  trivial

theorem unique_place_above_parameter (n : ℕ) :
    ∃! C : ValuationSubring (embeddedField n),
      C.comap (algebraMap (Base n) (embeddedField n)) = baseValuationRing n :=
  ⟨valuationRing n, valuationRing_restrict n, fun C hC => valuationRing_unique n C hC⟩

end Ree.RationalEquationField
