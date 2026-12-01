/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalPlaceUniqueness
public import Ladic.StableValuationIntegralClosure

@[expose] public section

/-! The rational valuation ring is the integral closure of the base
valuation ring in the rational equation field. This identifies the
algebraic local normalization, without constructing a global curve. -/

namespace Ree.RationalEquationField

noncomputable instance localBaseFieldAlgebra (n : ℕ) :
    Algebra (baseValuationRing n) (embeddedField n) :=
  ((algebraMap (Base n) (embeddedField n)).comp (baseValuationRing n).subtype).toAlgebra

instance localBaseFieldTower (n : ℕ) :
    IsScalarTower (baseValuationRing n) (Base n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable def localBaseMap (n : ℕ) : baseValuationRing n →+* valuationRing n :=
  ((algebraMap (Base n) (embeddedField n)).comp (baseValuationRing n).subtype).codRestrict
    (valuationRing n).toSubring (by
      intro x
      change (x : Base n) ∈ (valuationRing n).comap (algebraMap (Base n) (embeddedField n))
      rw [valuationRing_restrict]
      exact x.property)

noncomputable instance localBaseRingAlgebra (n : ℕ) :
    Algebra (baseValuationRing n) (valuationRing n) := (localBaseMap n).toAlgebra

instance localBaseRingTower (n : ℕ) :
    IsScalarTower (baseValuationRing n) (valuationRing n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance valuationRing_integralClosure (n : ℕ) :
    IsIntegralClosure (valuationRing n) (baseValuationRing n) (embeddedField n) :=
  Ladic.stable_valuation_isIntegralClosure (Base n) (baseValuationRing n) (valuationRing n)
    (valuationRing_restrict n) (decompositionSubgroup_eq_top n)

/-- The canonical integral closure is identified with the constructed DVR. -/
noncomputable def normalizationEquiv (n : ℕ) :
    integralClosure (baseValuationRing n) (embeddedField n) ≃ₐ[baseValuationRing n]
      valuationRing n :=
  IsIntegralClosure.equiv (baseValuationRing n)
    (integralClosure (baseValuationRing n) (embeddedField n)) (embeddedField n) (valuationRing n)

theorem normalizationEquiv_coe (n : ℕ)
    (x : integralClosure (baseValuationRing n) (embeddedField n)) :
    (normalizationEquiv n x : embeddedField n) = (x : embeddedField n) :=
  IsIntegralClosure.algebraMap_equiv (baseValuationRing n)
    (integralClosure (baseValuationRing n) (embeddedField n)) (embeddedField n) (valuationRing n) x

end Ree.RationalEquationField
