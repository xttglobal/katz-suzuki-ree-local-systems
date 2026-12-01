/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalRegular
public import Ladic.SchemeLocalizedStalk
public import Mathlib.AlgebraicGeometry.FunctionField

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry

/-- The affine point obtained from the valuation ring's closed point. -/
def markedAffinePoint (n : ℕ) : affineChart n :=
  Ladic.localizationPoint (.of (affineNormalization n)) (.of (valuationRing n))

/-- The marked point of the glued equation model. -/
def markedPoint (n : ℕ) : gluedScheme n := affineToGlued n (markedAffinePoint n)

theorem localToAffine_closedPoint (n : ℕ) :
    localToAffine n (IsLocalRing.closedPoint (valuationRing n)) = markedAffinePoint n := rfl

theorem geometricClosedPoint_value (n : ℕ)
    (x : Spec (.of (LaurentTower.Constants n))) :
    geometricClosedPoint n x = IsLocalRing.closedPoint (valuationRing n) := by
  change PrimeSpectrum.comap (IsLocalRing.residue (valuationRing n))
      (PrimeSpectrum.comap (residueEquiv n).symm.toRingHom x) = _
  exact IsLocalRing.PrimeSpectrum.comap_residue (valuationRing n) _

def markedGeometricPoint (n : ℕ) : constantsScheme n ⟶ gluedScheme n :=
  geometricClosedPoint n ≫ localToAffine n ≫ affineToGlued n

theorem markedGeometricPoint_value (n : ℕ) (x : constantsScheme n) :
    markedGeometricPoint n x = markedPoint n := by
  exact congrArg (affineToGlued n)
    ((congrArg (localToAffine n) (geometricClosedPoint_value n x)).trans
      (localToAffine_closedPoint n))

def markedAffineStalkEquiv (n : ℕ) :
    (affineChart n).presheaf.stalk (markedAffinePoint n) ≃+*
      valuationRing n :=
  Ladic.localizedStalkEquiv (.of (affineNormalization n)) (.of (valuationRing n))
    (Algebra.algebraMapSubmonoid (affineNormalization n) (basePrime n).asIdeal.primeCompl)

def markedStalkEquiv (n : ℕ) :
    (gluedScheme n).presheaf.stalk (markedPoint n) ≃+* valuationRing n :=
  (asIso ((affineToGlued n).stalkMap (markedAffinePoint n))).commRingCatIsoToRingEquiv.trans
    (markedAffineStalkEquiv n)

instance markedStalk_discrete (n : ℕ) :
    IsDiscreteValuationRing ((gluedScheme n).presheaf.stalk (markedPoint n)) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (markedStalkEquiv n).symm

def markedResidueEquiv (n : ℕ) :
    IsLocalRing.ResidueField ((gluedScheme n).presheaf.stalk (markedPoint n)) ≃+*
      LaurentTower.Constants n :=
  (IsLocalRing.ResidueField.mapEquiv (markedStalkEquiv n)).trans (residueEquiv n).symm

/-- Chart functions in the marked global stalk, using the open-chart stalk map. -/
def markedChartGerm (n : ℕ) :
    affineNormalization n →+* (gluedScheme n).presheaf.stalk (markedPoint n) :=
  (asIso ((affineToGlued n).stalkMap (markedAffinePoint n))).commRingCatIsoToRingEquiv.symm.toRingHom.comp
    (StructureSheaf.toStalk (affineNormalization n) (markedAffinePoint n)).hom

theorem markedStalkEquiv_chartGerm (n : ℕ) (r : affineNormalization n) :
    markedStalkEquiv n (markedChartGerm n r) =
      algebraMap (affineNormalization n) (valuationRing n) r := by
  let e : (gluedScheme n).presheaf.stalk (markedPoint n) ≃+*
      (affineChart n).presheaf.stalk (markedAffinePoint n) :=
    (asIso ((affineToGlued n).stalkMap (markedAffinePoint n))).commRingCatIsoToRingEquiv
  let x := StructureSheaf.toStalk (affineNormalization n) (markedAffinePoint n) r
  change markedAffineStalkEquiv n (e (e.symm x)) = _
  exact (congrArg (markedAffineStalkEquiv n) (e.apply_symm_apply x)).trans
    (Ladic.localizedStalkEquiv_toStalk (.of (affineNormalization n)) (.of (valuationRing n))
      (Algebra.algebraMapSubmonoid (affineNormalization n) (basePrime n).asIdeal.primeCompl) r)

end Ree.RationalEquationField
