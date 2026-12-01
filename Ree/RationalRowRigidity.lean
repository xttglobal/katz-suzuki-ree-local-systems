/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalBorelRow
public import Ladic.ProjectiveRowDescent

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CoordinateChange Matrix

def matrixCoefficientHom (n : ℕ) :
    GL (Fin 7) (ReeField n) →* Matrix (Fin 7) (Fin 7) (embeddedField n) :=
  (((finiteConstantEmbedding n).comp (frobenius (ReeField n) 3)).mapMatrix).toMonoidHom.comp
    (Units.coeHom (Matrix (Fin 7) (Fin 7) (ReeField n)))

theorem matrixCoefficientHom_fixed (n : ℕ)
    (e : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n)
    (g : GL (Fin 7) (ReeField n)) (i j : Fin 7) :
    e (matrixCoefficientHom n g i j) = matrixCoefficientHom n g i j :=
  constantAutomorphism_fixes_finiteConstants n e
    (frobenius (ReeField n) 3 ((g : Matrix (Fin 7) (Fin 7) (ReeField n)) i j))

theorem equationRow_rigid (n : ℕ)
    (e : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n)
    (a : embeddedField n)
    (he : ∀ i, e (involutionRow n (coordinates n) i) = a * involutionRow n (coordinates n) i) :
    e = 1 := by
  have ha : a = 1 := by
    have hi := he (0 : Fin 7)
    change e 1 = a * 1 at hi
    simpa only [map_one, mul_one] using hi.symm
  apply algEquiv_eq_of_coordinates (LaurentTower.Constants n)
    (coordinates n) (coordinates_generate_constants n) e 1
  change mapCoordinates e.toRingEquiv.toRingHom (coordinates n) = coordinates n
  apply coordinates_eq_of_involutionRow_eq n (e (pole n)) (pole n) _ _
    (mapCoordinates_solution n (pole n) (coordinates n) e.toRingEquiv.toRingHom (equations n))
    (equations n)
  rw [map_involutionRow]
  funext i
  change e (involutionRow n (coordinates n) i) = involutionRow n (coordinates n) i
  rw [he i, ha, one_mul]

theorem matrixCoefficientHom_weyl (n : ℕ) :
    matrixCoefficientHom n (reeWeylGL n) = reeWeylMatrix (embeddedField n) := by
  change (reeWeylMatrix (ReeField n)).map
    ((finiteConstantEmbedding n).comp (frobenius (ReeField n) 3)) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reeWeylMatrix]

end Ree.RationalEquationField
