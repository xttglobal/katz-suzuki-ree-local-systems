/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.ActualRationalInfinityStalkCoordinate
import Ladic.PolynomialZeroStalkLaurentCompletion

/-! The inverse chart identifies the original rational infinity stalk
with the polynomial-zero stalk. Both are the localization at (X), and
this identification retains the inverse-chart germ. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Polynomial
set_option autoImplicit false

def actualRationalInfinityStalkLocalization (n : ℕ) :
    (gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n) ≃+*
      Ladic.PolynomialZeroStalk (LaurentTower.Constants n) := by
  let x : Spec (CommRingCat.of (PolynomialBase n)) :=
    ⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩
  let A := (Spec (CommRingCat.of (PolynomialBase n))).presheaf.stalk x
  letI : Algebra (PolynomialBase n) A :=
    StructureSheaf.stalkAlgebra (CommRingCat.of (PolynomialBase n)) x
  letI : IsLocalization (Polynomial.idealX (LaurentTower.Constants n)).asIdeal.primeCompl A := by
    have h : IsLocalization.AtPrime A x.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk (CommRingCat.of (PolynomialBase n)) x
    have hx : x.asIdeal = (Polynomial.idealX (LaurentTower.Constants n)).asIdeal := by
      change Ideal.span {X - C (0 : LaurentTower.Constants n)} = _
      rw [map_zero, sub_zero, Polynomial.idealX_span]
    have hm : x.asIdeal.primeCompl =
        (Polynomial.idealX (LaurentTower.Constants n)).asIdeal.primeCompl := by
      ext p
      change p ∉ x.asIdeal ↔ p ∉ (Polynomial.idealX (LaurentTower.Constants n)).asIdeal
      rw [hx]
    exact (congrArg (fun M : Submonoid (PolynomialBase n) => IsLocalization M A) hm).mp h
  exact (asIso ((baseCoordinateChart n true).stalkMap x)).commRingCatIsoToRingEquiv.trans
    (IsLocalization.algEquiv (Polynomial.idealX (LaurentTower.Constants n)).asIdeal.primeCompl
      A (Ladic.PolynomialZeroStalk (LaurentTower.Constants n))).toRingEquiv

theorem actualRationalInfinityStalkLocalization_coordinate (n : ℕ) :
    actualRationalInfinityStalkLocalization n (actualRationalInfinityStalkCoordinate n) =
      algebraMap (PolynomialBase n) (Ladic.PolynomialZeroStalk (LaurentTower.Constants n)) X := by
  let x : Spec (CommRingCat.of (PolynomialBase n)) :=
    ⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩
  let A := (Spec (CommRingCat.of (PolynomialBase n))).presheaf.stalk x
  letI : Algebra (PolynomialBase n) A :=
    StructureSheaf.stalkAlgebra (CommRingCat.of (PolynomialBase n)) x
  letI : IsLocalization (Polynomial.idealX (LaurentTower.Constants n)).asIdeal.primeCompl A := by
    have h : IsLocalization.AtPrime A x.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk (CommRingCat.of (PolynomialBase n)) x
    have hx : x.asIdeal = (Polynomial.idealX (LaurentTower.Constants n)).asIdeal := by
      change Ideal.span {X - C (0 : LaurentTower.Constants n)} = _
      rw [map_zero, sub_zero, Polynomial.idealX_span]
    have hm : x.asIdeal.primeCompl =
        (Polynomial.idealX (LaurentTower.Constants n)).asIdeal.primeCompl := by
      ext p
      change p ∉ x.asIdeal ↔ p ∉ (Polynomial.idealX (LaurentTower.Constants n)).asIdeal
      rw [hx]
    exact (congrArg (fun M : Submonoid (PolynomialBase n) => IsLocalization M A) hm).mp h
  let e := IsLocalization.algEquiv (Polynomial.idealX (LaurentTower.Constants n)).asIdeal.primeCompl
    A (Ladic.PolynomialZeroStalk (LaurentTower.Constants n))
  have hc : (asIso ((baseCoordinateChart n true).stalkMap x)).commRingCatIsoToRingEquiv
      (actualRationalInfinityStalkCoordinate n) = StructureSheaf.toStalk (CommRingCat.of (PolynomialBase n)) x X :=
    (asIso ((baseCoordinateChart n true).stalkMap x)).commRingCatIsoToRingEquiv.apply_symm_apply _
  change e ((asIso ((baseCoordinateChart n true).stalkMap x)).commRingCatIsoToRingEquiv
    (actualRationalInfinityStalkCoordinate n)) = _
  rw [hc]
  exact e.commutes X

end Ree.RationalEquationField
