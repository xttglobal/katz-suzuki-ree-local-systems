/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalAffineNormalization
public import Ree.RationalLocalScheme

@[expose] public noncomputable section

/-! The finite flat normalization chart over the affine t-line pulls back
at t=0 to the previously constructed local scheme cover. -/

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry

def affineChart (n : ℕ) : Scheme := Spec (.of (affineNormalization n))

def affineBase (n : ℕ) : Scheme := Spec (.of (PolynomialBase n))

def affineCoverMap (n : ℕ) : affineChart n ⟶ affineBase n :=
  Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (affineNormalization n)))

instance affineCoverMap_finite (n : ℕ) : IsFinite (affineCoverMap n) :=
  (IsFinite.SpecMap_iff
    (CommRingCat.ofHom (algebraMap (PolynomialBase n) (affineNormalization n)))).mpr
      (RingHom.finite_algebraMap.mpr (affineNormalization_finite n))

theorem affineCoverMap_flat_surjective (n : ℕ) :
    Flat (affineCoverMap n) ∧ Surjective (affineCoverMap n) :=
  (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (algebraMap (PolynomialBase n) (affineNormalization n)))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)

def localToAffine (n : ℕ) : localScheme n ⟶ affineChart n :=
  Spec.map (CommRingCat.ofHom (algebraMap (affineNormalization n) (valuationRing n)))

def localBaseToAffine (n : ℕ) : localBaseScheme n ⟶ affineBase n :=
  Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (baseValuationRing n)))

instance localChart_pushout (n : ℕ) :
    Algebra.IsPushout (PolynomialBase n) (affineNormalization n)
      (baseValuationRing n) (valuationRing n) :=
  Algebra.isPushout_of_isLocalization (basePrime n).asIdeal.primeCompl
    (baseValuationRing n) (affineNormalization n) (valuationRing n)

theorem affineCoverMap_localization (n : ℕ) :
    IsPullback (localToAffine n) (localCover n) (affineCoverMap n) (localBaseToAffine n) :=
  isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout (PolynomialBase n) (affineNormalization n)
      (baseValuationRing n) (valuationRing n))

end Ree.RationalEquationField
