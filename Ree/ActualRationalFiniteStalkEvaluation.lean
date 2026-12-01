/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.RationalActualPointCover
import Ree.RationalBaseGenericPoint
import Ladic.IdentifiedChartStalkCoordinate
import Ladic.PolynomialPointLocalEvaluation

/-! Finite-point germs on the rational quotient: their residue
evaluation, coordinate value, and function-field images. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace Polynomial
set_option autoImplicit false

def actualRationalFiniteStalkRingHom (n : ℕ) (c : LaurentTower.Constants n) :
    PolynomialBase n →+* (gluedBaseScheme n).presheaf.stalk (baseFinitePoint n c) :=
  (asIso ((baseCoordinateChart n false).stalkMap
    ⟨Ladic.polynomialPointIdeal c, inferInstance⟩)).commRingCatIsoToRingEquiv.symm.toRingHom.comp
      (StructureSheaf.toStalk (CommRingCat.of (PolynomialBase n))
        ⟨Ladic.polynomialPointIdeal c, inferInstance⟩).hom

def actualRationalFiniteStalkGerm (n : ℕ) (c : LaurentTower.Constants n) (p : PolynomialBase n) :
    (gluedBaseScheme n).presheaf.stalk (baseFinitePoint n c) :=
  actualRationalFiniteStalkRingHom n c p

def actualRationalFiniteStalkEvaluation (n : ℕ) (c : LaurentTower.Constants n) :
    (gluedBaseScheme n).presheaf.stalk (baseFinitePoint n c) →+* LaurentTower.Constants n := by
  let x : Spec (CommRingCat.of (PolynomialBase n)) := ⟨Ladic.polynomialPointIdeal c, inferInstance⟩
  let A := (Spec (CommRingCat.of (PolynomialBase n))).presheaf.stalk x
  letI : Algebra (PolynomialBase n) A :=
    StructureSheaf.stalkAlgebra (CommRingCat.of (PolynomialBase n)) x
  letI : IsLocalization (Ladic.polynomialPointIdeal c).primeCompl A :=
    StructureSheaf.IsLocalization.to_stalk (CommRingCat.of (PolynomialBase n)) x
  exact (Ladic.polynomialPointLocalEvaluation A c).comp
    (asIso ((baseCoordinateChart n false).stalkMap x)).commRingCatIsoToRingEquiv.toRingHom

theorem actualRationalFiniteStalkEvaluation_germ (n : ℕ) (c : LaurentTower.Constants n)
    (p : PolynomialBase n) :
    actualRationalFiniteStalkEvaluation n c (actualRationalFiniteStalkGerm n c p) = p.eval c := by
  let x : Spec (CommRingCat.of (PolynomialBase n)) := ⟨Ladic.polynomialPointIdeal c, inferInstance⟩
  let A := (Spec (CommRingCat.of (PolynomialBase n))).presheaf.stalk x
  letI : Algebra (PolynomialBase n) A :=
    StructureSheaf.stalkAlgebra (CommRingCat.of (PolynomialBase n)) x
  letI : IsLocalization (Ladic.polynomialPointIdeal c).primeCompl A :=
    StructureSheaf.IsLocalization.to_stalk (CommRingCat.of (PolynomialBase n)) x
  change Ladic.polynomialPointLocalEvaluation A c
    ((asIso ((baseCoordinateChart n false).stalkMap x)).commRingCatIsoToRingEquiv
      ((asIso ((baseCoordinateChart n false).stalkMap x)).commRingCatIsoToRingEquiv.symm
        (StructureSheaf.toStalk (CommRingCat.of (PolynomialBase n)) x p))) = _
  rw [RingEquiv.apply_symm_apply]
  exact Ladic.polynomialPointLocalEvaluation_polynomial A c p

theorem actualRationalFiniteStalkGerm_field (n : ℕ) (c : LaurentTower.Constants n)
    (p : PolynomialBase n) :
    baseFunctionFieldEquiv n
      (algebraMap ((gluedBaseScheme n).presheaf.stalk (baseFinitePoint n c))
        (gluedBaseScheme n).functionField (actualRationalFiniteStalkGerm n c p)) =
      algebraMap (PolynomialBase n) (Base n) p := by
  have hd : Spec.map (CommRingCat.ofHom ((RingEquiv.refl (Base n)).toRingHom.comp
      (algebraMap (PolynomialBase n) (Base n)))) ≫ baseCoordinateChart n false =
        baseGenericPoint n := (baseGenericPoint_chart n).symm
  exact Ladic.identifiedChartStalkCoordinate_fractionField
    (baseCoordinateChart n false) (baseFunctionFieldEquiv n) (RingEquiv.refl (Base n)) hd
    ⟨Ladic.polynomialPointIdeal c, inferInstance⟩ p

end Ree.RationalEquationField
