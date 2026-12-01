/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalLocalNormalization
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

@[expose] public section

/-! The local normalization is finite free of the full Borel degree over
the rational base valuation ring. The proof uses finite separability and
the field degree, not a second pole-order calculation. -/

namespace Ree.RationalEquationField

instance baseValuation_nontrivial (n : ℕ) : (baseValuation n).IsNontrivial := by
  apply Valuation.IsNontrivial_iff_exists_one_lt.mpr
  refine ⟨quotient n, ?_⟩
  change 1 < LaurentTower.baseValuation n
    (algebraMap (Base n) (LaurentTower.Base n) (quotient n))
  rw [quotient_to_laurent]
  exact LaurentTower.base_quotient_gt_one n

instance baseValuation_discrete (n : ℕ) : (baseValuation n).IsRankOneDiscrete := inferInstance

instance baseValuationRing_discrete (n : ℕ) : IsDiscreteValuationRing (baseValuationRing n) :=
  inferInstanceAs (IsDiscreteValuationRing (baseValuation n).valuationSubring)

instance baseValuationRing_integrallyClosed (n : ℕ) : IsIntegrallyClosed (baseValuationRing n) :=
  (Valuation.valuationSubring.integers (baseValuation n)).isIntegrallyClosed

instance localBaseField_torsionFree (n : ℕ) :
    Module.IsTorsionFree (baseValuationRing n) (embeddedField n) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((algebraMap (Base n) (embeddedField n)).injective.comp Subtype.val_injective)

instance valuationRing_finite (n : ℕ) : Module.Finite (baseValuationRing n) (valuationRing n) :=
  IsIntegralClosure.finite (baseValuationRing n) (Base n) (embeddedField n) (valuationRing n)

instance valuationRing_free (n : ℕ) : Module.Free (baseValuationRing n) (valuationRing n) :=
  IsIntegralClosure.module_free (baseValuationRing n) (Base n) (embeddedField n) (valuationRing n)

theorem valuationRing_rank (n : ℕ) :
    Module.finrank (baseValuationRing n) (valuationRing n) = q n ^ 3 * (q n - 1) :=
  (IsIntegralClosure.rank (baseValuationRing n) (Base n) (embeddedField n) (valuationRing n)).trans
    (full_degree n)

end Ree.RationalEquationField
