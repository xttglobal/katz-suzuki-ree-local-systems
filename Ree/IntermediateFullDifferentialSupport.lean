/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalGenericDifferentialLength
public import Ree.IntermediateFiniteBranchSupport
public import Ree.IntermediateAtlasSeparability

/-! The original intermediate curve has zero generic differential. Its full
differential support and full differential branch image are finite. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace

theorem reeIntermediateCurve_generic_differential_length_zero (n : ℕ) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (genericPoint (gluedBaseScheme n)) = 0 := by
  letI := Localization.Away.isDomain (reeIntermediateAtlasCoordinate n false false).denom_ne_zero
  have hg := genericPoint_eq_of_isOpenImmersion (reeIntermediateAtlasSource n false false)
  rw [genericPoint_eq_bot_of_affine] at hg
  have hc := Ladic.schemeStalkDifferentialLength_chart (reeIntermediateCurve n)
    (reeIntermediateAtlasMap n false false) (reeIntermediateAtlasSource n false false)
    (baseCoordinateChart n false) (reeIntermediateAtlas_factor n false false)
      (⊥ : PrimeSpectrum (reeIntermediateAtlasRing n false false))
  exact (congrArg (Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)) hg).symm.trans
    (hc.trans (Ladic.rationalSchemeGenericDifferentialLength_zero
      (reeIntermediateAtlasCoordinate n false false).num
      (reeIntermediateAtlasCoordinate n false false).denom
      (reeIntermediateAtlasCoordinate n false false).denom_ne_zero
      (reeIntermediateAtlasWronskian_ne_zero n false false)))

theorem reeIntermediateCurve_differential_support_finite (n : ℕ) :
    {y : gluedBaseScheme n |
      Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n) y ≠ 0}.Finite :=
  (reeIntermediateCurve_nonGeneric_differential_support_finite n).subset
    (fun y hy => ⟨fun he => hy ((congrArg
      (Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)) he).trans
        (reeIntermediateCurve_generic_differential_length_zero n)), hy⟩)

def reeIntermediateDifferentialBranchLocus (n : ℕ) : Set (gluedBaseScheme n) :=
  (reeIntermediateCurve n) '' {y |
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n) y ≠ 0}

theorem reeIntermediateDifferentialBranchLocus_eq_closed (n : ℕ) :
    reeIntermediateDifferentialBranchLocus n = reeIntermediateClosedDifferentialBranchLocus n := by
  apply congrArg (fun S => (reeIntermediateCurve n) '' S)
  ext y
  constructor
  · intro hy
    exact ⟨fun he => hy ((congrArg
      (Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)) he).trans
        (reeIntermediateCurve_generic_differential_length_zero n)), hy⟩
  · exact fun hy => hy.2

theorem reeIntermediateDifferentialBranchLocus_finite (n : ℕ) :
    (reeIntermediateDifferentialBranchLocus n).Finite :=
  (reeIntermediateCurve_differential_support_finite n).image (reeIntermediateCurve n)

theorem reeIntermediateDifferentIdealSheafLength_generic_zero (n : ℕ) :
    reeIntermediateDifferentIdealSheafLength n (genericPoint (gluedBaseScheme n)) = 0 :=
  (reeIntermediateDifferentIdealSheafLength_eq_native n _).trans
    ((reeIntermediateNativeDifferentLength_eq_stalk n _).trans
      (reeIntermediateCurve_generic_differential_length_zero n))

theorem reeIntermediateDifferentIdealSheafLength_support_finite (n : ℕ) :
    {y : gluedBaseScheme n | reeIntermediateDifferentIdealSheafLength n y ≠ 0}.Finite :=
  (reeIntermediateCurve_differential_support_finite n).subset
    (fun y hy hz => hy ((reeIntermediateDifferentIdealSheafLength_eq_native n y).trans
      ((reeIntermediateNativeDifferentLength_eq_stalk n y).trans hz)))

end Ree.RationalEquationField
