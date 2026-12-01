/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalOrbitBranchPowerSeriesCompletion
import Ree.OriginalOrbitBranchCompletedConstantGerms

/-! The completed coordinate change fixes every same original geometric
coefficient. This follows on stalk germs before dense completion. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Polynomial
open scoped LaurentSeries RatFunc
set_option autoImplicit false

theorem actualRationalInfinityStalkLocalization_constant (n : ℕ)
    (c : LaurentTower.Constants n) :
    actualRationalInfinityStalkLocalization n (actualRationalInfinityConstantGerm n c) =
      algebraMap (PolynomialBase n) (Ladic.PolynomialZeroStalk (LaurentTower.Constants n))
        (C c) := by
  let x : Spec (CommRingCat.of (PolynomialBase n)) :=
    ⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩
  let A := (Spec (CommRingCat.of (PolynomialBase n))).presheaf.stalk x
  letI : Algebra (PolynomialBase n) A :=
    StructureSheaf.stalkAlgebra (CommRingCat.of (PolynomialBase n)) x
  letI : IsLocalization (Polynomial.idealX (LaurentTower.Constants n)).asIdeal.primeCompl A := by
    have h : IsLocalization.AtPrime A x.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk (CommRingCat.of (PolynomialBase n)) x
    have hi : x.asIdeal = (Polynomial.idealX (LaurentTower.Constants n)).asIdeal := by
      simp only [x, Polynomial.idealX_span, Ladic.polynomialPointIdeal, map_zero, sub_zero]
    have hm : x.asIdeal.primeCompl =
        (Polynomial.idealX (LaurentTower.Constants n)).asIdeal.primeCompl := by
      ext p
      change p ∉ x.asIdeal ↔ p ∉ (Polynomial.idealX (LaurentTower.Constants n)).asIdeal
      rw [hi]
    exact Eq.mp (congrArg (fun M : Submonoid (PolynomialBase n) => IsLocalization M A) hm) h
  let e := IsLocalization.algEquiv (Polynomial.idealX (LaurentTower.Constants n)).asIdeal.primeCompl
    A (Ladic.PolynomialZeroStalk (LaurentTower.Constants n))
  have hc : (asIso ((baseCoordinateChart n true).stalkMap x)).commRingCatIsoToRingEquiv
      (actualRationalInfinityConstantGerm n c) =
      StructureSheaf.toStalk (CommRingCat.of (PolynomialBase n)) x (C c) :=
    (asIso ((baseCoordinateChart n true).stalkMap x)).commRingCatIsoToRingEquiv.apply_symm_apply _
  change e ((asIso ((baseCoordinateChart n true).stalkMap x)).commRingCatIsoToRingEquiv
    (actualRationalInfinityConstantGerm n c)) = _
  rw [hc]
  exact e.commutes (C c)

theorem originalOrbitBranchPowerSeriesRingEquiv_C {n : ℕ} (hn : 1 ≤ n)
    (c : LaurentTower.Constants n) :
    (originalOrbitBranchPowerSeriesRingEquiv hn (PowerSeries.C c)).val =
      algebraMap (LaurentTower.Constants n) (LaurentTower.Base n) c := by
  have hs := originalOrbitMarkedLaurentIntegerCoordinateEquiv_source hn
    (actualRationalInfinityConstantGerm n c)
  rw [actualRationalInfinityStalkLocalization_constant] at hs
  have hc : Ladic.polynomialZeroStalkLaurentEmbedding (LaurentTower.Constants n)
      (algebraMap (PolynomialBase n) (Ladic.PolynomialZeroStalk (LaurentTower.Constants n))
        (C c)) =
      Ladic.powerSeriesLaurentIntegerRingEquiv (LaurentTower.Constants n) (PowerSeries.C c) := by
    apply Subtype.ext
    rw [Ladic.polynomialZeroStalkLaurentEmbedding_algebraMap]
    change algebraMap (PolynomialBase n) (LaurentTower.Base n) (C c) =
      ((PowerSeries.C c : PowerSeries (LaurentTower.Constants n)) : LaurentTower.Base n)
    rw [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C]
  rw [hc] at hs
  have he : originalOrbitBranchPowerSeriesRingEquiv hn (PowerSeries.C c) =
      originalOrbitInfinityStalkLaurentEmbedding hn (actualRationalInfinityConstantGerm n c) := by
    apply (originalOrbitMarkedLaurentIntegerCoordinateEquiv hn).injective
    change originalOrbitMarkedLaurentIntegerCoordinateEquiv hn
      ((originalOrbitMarkedLaurentIntegerCoordinateEquiv hn).symm
        (Ladic.powerSeriesLaurentIntegerRingEquiv (LaurentTower.Constants n) (PowerSeries.C c))) = _
    exact ((originalOrbitMarkedLaurentIntegerCoordinateEquiv hn).apply_symm_apply _).trans hs.symm
  rw [he]
  exact originalOrbitInfinityStalkLaurentEmbedding_constant hn c

end Ree.RationalEquationField
