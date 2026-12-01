/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalBaseLocalization
public import Ladic.IntegralClosureLocalization

@[expose] public noncomputable section

/-! A finite free affine normalization chart over k[t], and its exact
localization to the already constructed ring at the marked place. -/

namespace Ree.RationalEquationField

instance polynomialFieldAlgebra (n : ℕ) : Algebra (PolynomialBase n) (embeddedField n) :=
  ((algebraMap (Base n) (embeddedField n)).comp (algebraMap (PolynomialBase n) (Base n))).toAlgebra

instance polynomialFieldTower (n : ℕ) :
    IsScalarTower (PolynomialBase n) (Base n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance polynomialField_torsionFree (n : ℕ) :
    Module.IsTorsionFree (PolynomialBase n) (embeddedField n) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((algebraMap (Base n) (embeddedField n)).injective.comp
      (IsFractionRing.injective (PolynomialBase n) (Base n)))

instance polynomialLocalAlgebra (n : ℕ) : Algebra (PolynomialBase n) (valuationRing n) :=
  ((algebraMap (baseValuationRing n) (valuationRing n)).comp
    (algebraMap (PolynomialBase n) (baseValuationRing n))).toAlgebra

instance polynomialLocalTower (n : ℕ) :
    IsScalarTower (PolynomialBase n) (baseValuationRing n) (valuationRing n) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance polynomialBaseFieldTower (n : ℕ) :
    IsScalarTower (PolynomialBase n) (baseValuationRing n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance polynomialLocalFieldTower (n : ℕ) :
    IsScalarTower (PolynomialBase n) (valuationRing n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq' rfl

abbrev affineNormalization (n : ℕ) := integralClosure (PolynomialBase n) (embeddedField n)

instance affineNormalization_finite (n : ℕ) :
    Module.Finite (PolynomialBase n) (affineNormalization n) :=
  IsIntegralClosure.finite (PolynomialBase n) (Base n) (embeddedField n) (affineNormalization n)

instance affineNormalization_free (n : ℕ) :
    Module.Free (PolynomialBase n) (affineNormalization n) :=
  IsIntegralClosure.module_free (PolynomialBase n) (Base n) (embeddedField n) (affineNormalization n)

instance affineNormalization_dedekind (n : ℕ) : IsDedekindDomain (affineNormalization n) :=
  IsIntegralClosure.isDedekindDomain (PolynomialBase n) (Base n)
    (embeddedField n) (affineNormalization n)

theorem affineNormalization_rank (n : ℕ) :
    Module.finrank (PolynomialBase n) (affineNormalization n) = q n ^ 3 * (q n - 1) :=
  (IsIntegralClosure.rank (PolynomialBase n) (Base n) (embeddedField n)
    (affineNormalization n)).trans (full_degree n)

def affineToLocal (n : ℕ) : affineNormalization n →+* valuationRing n :=
  (affineNormalization n).val.toRingHom.codRestrict (valuationRing n).toSubring (by
    intro x
    have hx : IsIntegral (baseValuationRing n) (x : embeddedField n) := x.property.tower_top
    obtain ⟨a, ha⟩ := (IsIntegralClosure.isIntegral_iff (A := valuationRing n)).mp hx
    change (x : embeddedField n) ∈ valuationRing n
    rw [← ha]
    exact a.property)

instance (priority := 2000) affineLocalAlgebra (n : ℕ) :
    Algebra (affineNormalization n) (valuationRing n) :=
  (affineToLocal n).toAlgebra

-- The generic Subalgebra scalar restriction would search for an action
-- of the entire fraction field on the valuation ring. Use the map.
instance (priority := 2000) affineLocalSMul (n : ℕ) :
    SMul (affineNormalization n) (valuationRing n) :=
  (affineLocalAlgebra n).toSMul

instance affineLocalFieldTower (n : ℕ) :
    IsScalarTower (affineNormalization n) (valuationRing n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance polynomialAffineLocalTower (n : ℕ) :
    IsScalarTower (PolynomialBase n) (affineNormalization n) (valuationRing n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)

instance affineToLocal_localization (n : ℕ) :
    IsLocalization
      (Algebra.algebraMapSubmonoid (affineNormalization n) (basePrime n).asIdeal.primeCompl)
      (valuationRing n) :=
  Ladic.integralClosure_localization (PolynomialBase n) (baseValuationRing n)
    (affineNormalization n) (valuationRing n) (embeddedField n) (basePrime n).asIdeal.primeCompl

end Ree.RationalEquationField
