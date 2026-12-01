/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalGluedScheme
public import Ladic.SchemeBinaryPullback
public import Ladic.SchemeBinaryDescent

@[expose] public noncomputable section

/-! The affine chart squares of the glued map are cartesian. Finiteness
and flatness descend from the two already checked affine covers. -/

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry

theorem gluedCoverMap_affine_pullback (n : ℕ) :
    IsPullback (affineToGlued n) (affineCoverMap n)
      (gluedCoverMap n) (affineBaseToGlued n) :=
  Ladic.binaryGluing_pullback_left
    (overlapToAffine n) (overlapToInfinity n)
    (overlapBaseToAffine n) (overlapBaseToInfinity n)
    (affineCoverMap n) (infinityCoverMap n) (overlapCoverMap n)
    (gluedCoverMap n) (affineToGlued_cover n) (infinityToGlued_cover n)
    (infinityCoverMap_overlap n)

theorem gluedCoverMap_infinity_pullback (n : ℕ) :
    IsPullback (infinityToGlued n) (infinityCoverMap n)
      (gluedCoverMap n) (infinityBaseToGlued n) :=
  Ladic.binaryGluing_pullback_right
    (overlapToAffine n) (overlapToInfinity n)
    (overlapBaseToAffine n) (overlapBaseToInfinity n)
    (affineCoverMap n) (infinityCoverMap n) (overlapCoverMap n)
    (gluedCoverMap n) (affineToGlued_cover n) (infinityToGlued_cover n)
    (affineCoverMap_overlap n)

instance gluedCoverMap_finite (n : ℕ) : IsFinite (gluedCoverMap n) :=
  Ladic.property_of_binary_pullbacks (@IsFinite)
    (affineBaseToGlued n) (infinityBaseToGlued n) (gluedBaseScheme_covered n)
    (gluedCoverMap n) (affineToGlued n) (infinityToGlued n)
    (affineCoverMap n) (infinityCoverMap n)
    (gluedCoverMap_affine_pullback n) (gluedCoverMap_infinity_pullback n)
    (affineCoverMap_finite n) (infinityCoverMap_finite n)

instance gluedCoverMap_flat (n : ℕ) : Flat (gluedCoverMap n) :=
  Ladic.property_of_binary_pullbacks (@Flat)
    (affineBaseToGlued n) (infinityBaseToGlued n) (gluedBaseScheme_covered n)
    (gluedCoverMap n) (affineToGlued n) (infinityToGlued n)
    (affineCoverMap n) (infinityCoverMap n)
    (gluedCoverMap_affine_pullback n) (gluedCoverMap_infinity_pullback n)
    (affineCoverMap_flat_surjective n).1 (infinityCoverMap_flat_surjective n).1

end Ree.RationalEquationField
