/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalMarkedStalk
public import Ladic.SchemeDimensionCharts
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

@[expose] public section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry

theorem gluedScheme_dimension_le_one (n : ℕ) : topologicalKrullDim (gluedScheme n) ≤ 1 := by
  apply Ladic.schemeDimension_le_of_binaryCover (affineToGlued n) (infinityToGlued n)
    (gluedScheme_covered n) 1
  · intro x
    exact Ladic.specStalk_dimension_le (.of (affineNormalization n)) 1 x
  · intro x
    exact Ladic.specStalk_dimension_le (.of (infinityNormalization n)) 1 x

theorem gluedBaseScheme_dimension_le_one (n : ℕ) :
    topologicalKrullDim (gluedBaseScheme n) ≤ 1 := by
  apply Ladic.schemeDimension_le_of_binaryCover (affineBaseToGlued n) (infinityBaseToGlued n)
    (gluedBaseScheme_covered n) 1
  · intro x
    exact Ladic.specStalk_dimension_le (.of (PolynomialBase n)) 1 x
  · intro x
    exact Ladic.specStalk_dimension_le (.of (infinityBase n)) 1 x

theorem gluedScheme_dimension_one (n : ℕ) : topologicalKrullDim (gluedScheme n) = 1 := by
  apply le_antisymm (gluedScheme_dimension_le_one n)
  rw [Ladic.schemeDimension_eq_iSup_stalk]
  have h := le_iSup (fun x : gluedScheme n => ringKrullDim ((gluedScheme n).presheaf.stalk x))
    (markedPoint n)
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one
    ((gluedScheme n).presheaf.stalk (markedPoint n))] at h
  exact h

theorem gluedBaseScheme_dimension_one (n : ℕ) : topologicalKrullDim (gluedBaseScheme n) = 1 := by
  apply le_antisymm (gluedBaseScheme_dimension_le_one n)
  calc
    1 = topologicalKrullDim (affineBase n) := by
      change (1 : WithBot ℕ∞) = topologicalKrullDim (PrimeSpectrum (PolynomialBase n))
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
        IsPrincipalIdealRing.ringKrullDim_eq_one (PolynomialBase n)
          (Polynomial.not_isField (LaurentTower.Constants n))]
    _ ≤ topologicalKrullDim (gluedBaseScheme n) :=
      (affineBaseToGlued n).isOpenEmbedding.isInducing.topologicalKrullDim_le

end Ree.RationalEquationField
