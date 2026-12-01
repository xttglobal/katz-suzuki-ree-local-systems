/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatDecomposition
public import Ree.RationalBruhatMarkedPoint

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry

/-- In the Ree action on the proper equation curve, the entire
marked-point stabilizer is the embedded Borel subgroup. -/
theorem matrixCurveAction_fixes_markedPoint_iff (n : ℕ) (g : ReeMatrixGroup n) :
    (matrixCurveAction n g).hom (markedPoint n) = markedPoint n ↔
      g ∈ (matrixGroupBorel n).range := by
  have hg : g.val ∈ matrixBruhatCells n := by
    rw [← matrixGroup_eq_bruhatCells]
    exact g.property
  rw [matrixCurveAction_fixes_markedPoint_iff_of_mem_cells n g hg]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, Subtype.ext hb⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, rfl⟩

theorem matrixCurveAction_fixes_markedGeometricPoint_iff (n : ℕ)
    (g : ReeMatrixGroup n) :
    markedGeometricPoint n ≫ (matrixCurveAction n g).hom = markedGeometricPoint n ↔
      g ∈ (matrixGroupBorel n).range := by
  constructor
  · intro he
    apply (matrixCurveAction_fixes_markedPoint_iff n g).mp
    let x : constantsScheme n := IsLocalRing.closedPoint (LaurentTower.Constants n)
    have hx := congrArg (fun f : constantsScheme n ⟶ gluedScheme n => f x) he
    change (matrixCurveAction n g).hom (markedGeometricPoint n x) =
      markedGeometricPoint n x at hx
    simpa only [markedGeometricPoint_value] using hx
  · rintro ⟨b, rfl⟩
    exact matrixCurveAction_borel_fixes_markedGeometricPoint n b

end Ree.RationalEquationField
