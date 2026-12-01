/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalOverlapNormalization
public import Ree.RationalInfinityChart

@[expose] public noncomputable section

/-! The common normalization overlap is open in both charts. Its cover
is the base change of each affine cover to the common base overlap. -/

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry

instance affineOverlap_away (n : ℕ) :
    IsLocalization.Away
      (algebraMap (PolynomialBase n) (affineNormalization n) Polynomial.X)
      (overlapNormalization n) := by
  simpa only [IsLocalization.Away, Algebra.algebraMapSubmonoid_powers] using
    affineOverlap_localization n

instance infinityOverlap_away (n : ℕ) :
    IsLocalization.Away
      (algebraMap (infinityBase n) (infinityNormalization n) (infinityCoordinate n))
      (overlapNormalization n) := by
  simpa only [IsLocalization.Away, Algebra.algebraMapSubmonoid_powers] using
    infinityOverlap_localization n

def overlapScheme (n : ℕ) : Scheme := Spec (.of (overlapNormalization n))

def overlapBaseScheme (n : ℕ) : Scheme := Spec (.of (overlapBase n))

def overlapCoverMap (n : ℕ) : overlapScheme n ⟶ overlapBaseScheme n :=
  Spec.map (CommRingCat.ofHom (algebraMap (overlapBase n) (overlapNormalization n)))

def overlapToAffine (n : ℕ) : overlapScheme n ⟶ affineChart n :=
  Spec.map (CommRingCat.ofHom (algebraMap (affineNormalization n) (overlapNormalization n)))

def overlapToInfinity (n : ℕ) : overlapScheme n ⟶ infinityChart n :=
  Spec.map (CommRingCat.ofHom (algebraMap (infinityNormalization n) (overlapNormalization n)))

def overlapBaseToAffine (n : ℕ) : overlapBaseScheme n ⟶ affineBase n :=
  Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (overlapBase n)))

def overlapBaseToInfinity (n : ℕ) : overlapBaseScheme n ⟶ infinityBaseScheme n :=
  Spec.map (CommRingCat.ofHom (algebraMap (infinityBase n) (overlapBase n)))

instance overlapToAffine_open (n : ℕ) : IsOpenImmersion (overlapToAffine n) :=
  IsOpenImmersion.of_isLocalization
    (algebraMap (PolynomialBase n) (affineNormalization n) Polynomial.X)

instance overlapToInfinity_open (n : ℕ) : IsOpenImmersion (overlapToInfinity n) :=
  IsOpenImmersion.of_isLocalization
    (algebraMap (infinityBase n) (infinityNormalization n) (infinityCoordinate n))

instance overlapBaseToAffine_open (n : ℕ) : IsOpenImmersion (overlapBaseToAffine n) :=
  IsOpenImmersion.of_isLocalization (Polynomial.X : PolynomialBase n)

instance overlapBaseToInfinity_open (n : ℕ) : IsOpenImmersion (overlapBaseToInfinity n) :=
  IsOpenImmersion.of_isLocalization (infinityCoordinate n)

instance affineOverlap_pushout (n : ℕ) :
    Algebra.IsPushout (PolynomialBase n) (affineNormalization n)
      (overlapBase n) (overlapNormalization n) :=
  Algebra.isPushout_of_isLocalization (Submonoid.powers (Polynomial.X : PolynomialBase n))
    (overlapBase n) (affineNormalization n) (overlapNormalization n)

instance infinityOverlap_pushout (n : ℕ) :
    Algebra.IsPushout (infinityBase n) (infinityNormalization n)
      (overlapBase n) (overlapNormalization n) :=
  Algebra.isPushout_of_isLocalization (Submonoid.powers (infinityCoordinate n))
    (overlapBase n) (infinityNormalization n) (overlapNormalization n)

theorem affineCoverMap_overlap (n : ℕ) :
    IsPullback (overlapToAffine n) (overlapCoverMap n)
      (affineCoverMap n) (overlapBaseToAffine n) :=
  isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout (PolynomialBase n) (affineNormalization n)
      (overlapBase n) (overlapNormalization n))

theorem infinityCoverMap_overlap (n : ℕ) :
    IsPullback (overlapToInfinity n) (overlapCoverMap n)
      (infinityCoverMap n) (overlapBaseToInfinity n) :=
  isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout (infinityBase n) (infinityNormalization n)
      (overlapBase n) (overlapNormalization n))

end Ree.RationalEquationField
