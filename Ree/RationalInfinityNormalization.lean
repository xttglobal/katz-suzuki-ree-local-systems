/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalInversion
public import Ree.RationalAffineNormalization

@[expose] public noncomputable section

/-! The complementary normalization chart uses k[t⁻¹] as a subring of
the original rational base, and the same embedded equation field. -/

namespace Ree.RationalEquationField

abbrev infinityBase (n : ℕ) := Ladic.RationalInversion.polynomialRing (LaurentTower.Constants n)

instance (priority := 2000) infinityFieldAlgebra (n : ℕ) :
    Algebra (infinityBase n) (embeddedField n) :=
  ((algebraMap (Base n) (embeddedField n)).comp (infinityBase n).val.toRingHom).toAlgebra

instance (priority := 2000) infinityFieldSMul (n : ℕ) :
    SMul (infinityBase n) (embeddedField n) := (infinityFieldAlgebra n).toSMul

instance (priority := 2000) infinityFieldModule (n : ℕ) :
    Module (infinityBase n) (embeddedField n) := Algebra.toModule

instance (priority := 2000) infinityFieldTower (n : ℕ) :
    IsScalarTower (infinityBase n) (Base n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance infinityField_torsionFree (n : ℕ) :
    Module.IsTorsionFree (infinityBase n) (embeddedField n) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((algebraMap (Base n) (embeddedField n)).injective.comp Subtype.val_injective)

abbrev infinityNormalization (n : ℕ) := integralClosure (infinityBase n) (embeddedField n)

-- Select the integral-closure action directly. Generic Subalgebra
-- restriction otherwise searches for a fraction-field action on this ring.
instance (priority := 2000) infinityNormalization_algebra (n : ℕ) :
    Algebra (infinityBase n) (infinityNormalization n) := (infinityNormalization n).algebra

instance (priority := 2000) infinityNormalization_smul (n : ℕ) :
    SMul (infinityBase n) (infinityNormalization n) :=
  (infinityNormalization_algebra n).toSMul

instance (priority := 2000) infinityNormalization_module (n : ℕ) :
    Module (infinityBase n) (infinityNormalization n) := Algebra.toModule

instance (priority := 2000) infinityNormalization_tower (n : ℕ) :
    IsScalarTower (infinityBase n) (infinityNormalization n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance infinityNormalization_finite (n : ℕ) :
    Module.Finite (infinityBase n) (infinityNormalization n) :=
  IsIntegralClosure.finite (infinityBase n) (Base n) (embeddedField n) (infinityNormalization n)

instance infinityNormalization_free (n : ℕ) :
    Module.Free (infinityBase n) (infinityNormalization n) :=
  IsIntegralClosure.module_free (infinityBase n) (Base n) (embeddedField n) (infinityNormalization n)

instance infinityNormalization_dedekind (n : ℕ) : IsDedekindDomain (infinityNormalization n) :=
  IsIntegralClosure.isDedekindDomain (infinityBase n) (Base n)
    (embeddedField n) (infinityNormalization n)

theorem infinityNormalization_rank (n : ℕ) :
    Module.finrank (infinityBase n) (infinityNormalization n) = q n ^ 3 * (q n - 1) :=
  (IsIntegralClosure.rank (infinityBase n) (Base n) (embeddedField n)
    (infinityNormalization n)).trans (full_degree n)

def infinityCoordinate (n : ℕ) : infinityBase n :=
  Ladic.RationalInversion.polynomialEquiv (LaurentTower.Constants n) Polynomial.X

theorem infinityCoordinate_coe (n : ℕ) : (infinityCoordinate n : Base n) = quotient n :=
  Ladic.RationalInversion.polynomialEquiv_X (LaurentTower.Constants n)

end Ree.RationalEquationField
