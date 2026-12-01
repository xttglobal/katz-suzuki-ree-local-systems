/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalReeFieldAction
public import Ree.RationalConstantCurveGroup

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry

/-- The concrete Ree matrix group acts on the proper equation curve. -/
def matrixCurveAction (n : ℕ) : ReeMatrixGroup n →* Aut (gluedScheme n) :=
  (constantCurveHom n).comp (matrixFieldAction n)

theorem matrixCurveAction_generic (n : ℕ) (g : ReeMatrixGroup n) :
    equationGenericPoint n ≫ (matrixCurveAction n g).hom =
      Spec.map (CommRingCat.ofHom (matrixFieldAction n g)⁻¹.toRingEquiv.toRingHom) ≫
        equationGenericPoint n :=
  curveConstantAutomorphism_generic n (matrixFieldAction n g)⁻¹

theorem matrixCurveAction_over_constants (n : ℕ) (g : ReeMatrixGroup n) :
    (matrixCurveAction n g).hom ≫ equationStructure n = equationStructure n :=
  curveConstantAutomorphism_over n (matrixFieldAction n g)⁻¹

theorem matrixCurveAction_weyl (n : ℕ) :
    matrixCurveAction n ⟨reeWeylGL n, reeWeyl_mem n⟩ = curveInvolution n := by
  change curveConstantAutomorphism n
    (matrixFieldAction n ⟨reeWeylGL n, reeWeyl_mem n⟩)⁻¹ = curveConstantAutomorphism n (fieldInvolution n)
  rw [matrixFieldAction_weyl]
  congr 1
  apply inv_eq_of_mul_eq_one_right
  exact fieldInvolution_square n

theorem matrixCurveAction_borel_injective (n : ℕ) :
    Function.Injective (fun g : BorelGroup n => matrixCurveAction n (matrixGroupBorel n g)) :=
  (constantCurveHom_injective n).comp (matrixFieldAction_borel_injective n)

end Ree.RationalEquationField
