/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateGlobalDifferentIdealSheaf
public import Ladic.IdealSheafStalkLength

/-! The global different ideal sheaf has the established local coefficients
and total different length 2q³ on the original curve. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def reeIntermediateDifferentIdealSheafLength (n : ℕ) (z : gluedBaseScheme n) : ℕ∞ :=
  Ladic.idealSheafStalkQuotientLength (reeIntermediateDifferentIdealSheaf n) z

theorem reeIntermediateDifferentIdealSheafLength_eq_intrinsic (n : ℕ) (z : gluedBaseScheme n) :
    reeIntermediateDifferentIdealSheafLength n z = reeIntermediateDifferentialStalkIdealLength n z :=
  Ladic.idealSheafStalkQuotientLength_eq_kaehler
    (reeIntermediateDifferentIdealSheaf n) (reeIntermediateCurve n) z
    (reeIntermediateDifferentIdealSheaf_stalk n z)

theorem reeIntermediateDifferentIdealSheafLength_eq_native (n : ℕ) (z : gluedBaseScheme n) :
    reeIntermediateDifferentIdealSheafLength n z = reeIntermediateNativeDifferentLength n z :=
  (reeIntermediateDifferentIdealSheafLength_eq_intrinsic n z).trans
    (reeIntermediateDifferentialStalkIdealLength_eq_native n z)

theorem reeIntermediateDifferentIdealSheafLength_finite (n : ℕ) (c : LaurentTower.Constants n) :
    reeIntermediateDifferentIdealSheafLength n
      (baseCoordinateChart n false ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) =
        ((reeIntermediateWronskian n).rootMultiplicity c : ℕ∞) :=
  (reeIntermediateDifferentIdealSheafLength_eq_native n _).trans
    (reeIntermediateNativeDifferentLength_finite n c)

theorem reeIntermediateDifferentIdealSheafLength_infinity (n : ℕ) :
    reeIntermediateDifferentIdealSheafLength n
      (baseCoordinateChart n true ⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩) =
        (reeIntermediateInfinityOrder n : ℕ∞) :=
  (reeIntermediateDifferentIdealSheafLength_eq_native n _).trans
    (reeIntermediateNativeDifferentLength_infinity n)

theorem reeIntermediateDifferentIdealSheafLength_zero_off_support (n : ℕ)
    (c : LaurentTower.Constants n) (hc : c ∉ (reeIntermediateWronskian n).roots.toFinset) :
    reeIntermediateDifferentIdealSheafLength n
      (baseCoordinateChart n false ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) = 0 :=
  (reeIntermediateDifferentIdealSheafLength_eq_native n _).trans
    (reeIntermediateNativeDifferentLength_zero_off_support n c hc)

theorem reeIntermediateDifferentIdealSheafLength_total (n : ℕ) :
    (∑ c ∈ (reeIntermediateWronskian n).roots.toFinset,
      reeIntermediateDifferentIdealSheafLength n
        (baseCoordinateChart n false ⟨Ladic.polynomialPointIdeal c, inferInstance⟩)) +
      reeIntermediateDifferentIdealSheafLength n
        (baseCoordinateChart n true
          ⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩) =
      (2*q n^3 : ℕ) := by
  simp only [reeIntermediateDifferentIdealSheafLength_eq_native]
  exact reeIntermediateNativeDifferentLength_total n

end Ree.RationalEquationField
