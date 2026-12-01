/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatCoordinates
public import Mathlib.GroupTheory.GroupAction.Quotient
import Ree.GrossMarkedCosets

/-! Pure permutation consequences of the curve's marked-orbit
identification. Geometry is a private proof dependency, so subsequent
finite representation calculations do not load the entire curve library.
The proofs still use the checked geometric action. -/

@[expose] public noncomputable section
namespace Ree

abbrev MatrixMarkedCosets (n : ℕ) := ReeMatrixGroup n ⧸ (matrixGroupBorel n).range

instance (priority := 2000) matrixMarkedCosetAction (n : ℕ) :
    MulAction (ReeMatrixGroup n) (MatrixMarkedCosets n) := inferInstance

theorem matrixMarkedCosets_card (n : ℕ) : Nat.card (MatrixMarkedCosets n) = q n ^ 3 + 1 :=
  RationalEquationField.reeBorelCosets_card n

open RationalEquationField in
private theorem point_one (n : ℕ) :
    (reeBorelCosetPoint n ((1 : ReeMatrixGroup n) : MatrixMarkedCosets n)).val = markedPoint n := by
  change (matrixCurveAction n 1).hom (markedPoint n) = markedPoint n
  simpa only [map_one] using matrixCurveAction_borel_fixes_markedPoint n 1

open RationalEquationField in
private theorem point_eq_marked_iff (n : ℕ) (c : MatrixMarkedCosets n) :
    (reeBorelCosetPoint n c).val = markedPoint n ↔ c = ((1 : ReeMatrixGroup n) : MatrixMarkedCosets n) := by
  constructor
  · intro h
    exact reeBorelCosetPoint_injective n (Subtype.ext (h.trans (point_one n).symm))
  · rintro rfl
    exact point_one n

open RationalEquationField in
theorem matrixMarkedCosets_wild_fixed_iff (n : ℕ) (u : ThreeGroup n (ReeField n))
    (hu : u ≠ 1) (c : MatrixMarkedCosets n) :
    matrixGroupBorel n (borelWild n u) • c = c ↔
      c = ((1 : ReeMatrixGroup n) : MatrixMarkedCosets n) := by
  constructor
  · intro h
    apply (point_eq_marked_iff n c).mp
    apply (reeWildMatrix_fixed_on_markedOrbit_iff n u hu _ (reeBorelCosetPoint n c).property).mp
    exact (reeBorelCosetPoint_smul n (reeWildMatrix n u) c).symm.trans
      (congrArg (fun x => (reeBorelCosetPoint n x).val) h)
  · rintro rfl
    apply reeBorelCosetPoint_injective n
    apply Subtype.ext
    exact (reeBorelCosetPoint_smul n (matrixGroupBorel n (borelWild n u)) _).trans
      ((congrArg (fun x => (matrixCurveAction n (matrixGroupBorel n (borelWild n u))).hom x)
        (point_one n)).trans ((matrixCurveAction_borel_fixes_markedPoint n _).trans
          (point_one n).symm))

open RationalEquationField in
theorem matrixMarkedCosets_borel_orbit_iff (n : ℕ) (c d : MatrixMarkedCosets n) :
    (∃ b : BorelGroup n, matrixGroupBorel n b • c = d) ↔
      (c = ((1 : ReeMatrixGroup n) : MatrixMarkedCosets n) ↔
        d = ((1 : ReeMatrixGroup n) : MatrixMarkedCosets n)) := by
  rw [← point_eq_marked_iff n c, ← point_eq_marked_iff n d,
    ← reeBorel_markedOrbit_orbit_iff n (reeBorelCosetPoint n c) (reeBorelCosetPoint n d)]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, (reeBorelCosetPoint_smul n (matrixGroupBorel n b) c).symm.trans
      (congrArg (fun x => (reeBorelCosetPoint n x).val) hb)⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, reeBorelCosetPoint_injective n
      (Subtype.ext ((reeBorelCosetPoint_smul n (matrixGroupBorel n b) c).trans hb))⟩

open RationalEquationField in
theorem matrixMarkedCosets_weyl_ne_one (n : ℕ) :
    ((matrixGroupWeyl n : ReeMatrixGroup n) : MatrixMarkedCosets n) ≠ (1 : ReeMatrixGroup n) := by
  intro he
  have hp := congrArg (fun x => (reeBorelCosetPoint n x).val) he
  have hw : reeMarkedBigRepresentative n 1 = matrixGroupWeyl n := by
    simp only [reeMarkedBigRepresentative, map_one, one_mul]
    rfl
  apply reeMarkedBigPoint_ne_markedPoint n 1
  exact (congrArg (fun g => (matrixCurveAction n g).hom (markedPoint n)) hw).trans
    (hp.trans (point_one n))

end Ree
