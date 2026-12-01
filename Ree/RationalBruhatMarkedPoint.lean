/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalMarkedValuation
public import Ree.BruhatClosure

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry

theorem matrixCurveAction_borel_weyl_borel_moves_markedPoint (n : ℕ)
    (a b : BorelGroup n) :
    (matrixCurveAction n (matrixGroupBorel n a *
      ⟨reeWeylGL n, reeWeyl_mem n⟩ * matrixGroupBorel n b)).hom
        (markedPoint n) ≠ markedPoint n := by
  intro hx
  simp only [map_mul, Aut.Aut_mul_def, Iso.trans_hom, Scheme.Hom.comp_apply,
    matrixCurveAction_borel_fixes_markedPoint] at hx
  have hb := matrixCurveAction_borel_fixes_markedPoint n a
  have he := (matrixCurveAction n (matrixGroupBorel n a)).hom.homeomorph.injective
    (hx.trans hb.symm)
  exact matrixCurveAction_weyl_moves_markedPoint n he

/-- Every element in the candidate big Bruhat cell moves the marked point. -/
theorem matrixCurveAction_bigCell_moves_markedPoint (n : ℕ)
    (g : ReeMatrixGroup n) (hg : g.val ∈ matrixBigCell n) :
    (matrixCurveAction n g).hom (markedPoint n) ≠ markedPoint n := by
  rw [matrixBigCell_eq_doubleCoset] at hg
  obtain ⟨a, b, hab⟩ := hg
  have he : g = matrixGroupBorel n a *
      ⟨reeWeylGL n, reeWeyl_mem n⟩ * matrixGroupBorel n b := Subtype.ext hab
  rw [he]
  exact matrixCurveAction_borel_weyl_borel_moves_markedPoint n a b

/-- On the two known cells, the geometric marked stabilizer is exactly the Borel cell. -/
theorem matrixCurveAction_fixes_markedPoint_iff_of_mem_cells (n : ℕ)
    (g : ReeMatrixGroup n) (hg : g.val ∈ matrixBruhatCells n) :
    (matrixCurveAction n g).hom (markedPoint n) = markedPoint n ↔
      g.val ∈ matrixBorelCell n := by
  constructor
  · intro hx
    rcases hg with hb | hw
    · exact hb
    · exact False.elim (matrixCurveAction_bigCell_moves_markedPoint n g hw hx)
  · rintro ⟨b, hb⟩
    have he : g = matrixGroupBorel n b := Subtype.ext hb.symm
    rw [he]
    exact matrixCurveAction_borel_fixes_markedPoint n b

end Ree.RationalEquationField
