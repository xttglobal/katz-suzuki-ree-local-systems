/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.KLMMatrix
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

/-! # The concrete wild group embeds in the KLM matrices -/

namespace Ree

open Matrix

set_option maxRecDepth 4096 in
theorem klmMatrix_zero (n : ℕ) : klmMatrix n 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [klmMatrix]

theorem klmMatrix_injective (n : ℕ) :
    Function.Injective (fun p : ReeField n × ReeField n × ReeField n =>
      klmMatrix n p.1 p.2.1 p.2.2) := by
  rintro ⟨t,u,v⟩ ⟨s,a,b⟩ heq
  have ht : t = s := by
    simpa [klmMatrix] using congrArg (fun M => M 1 2) heq
  have hu : u = a := by
    apply (reeTheta n).injective
    simpa [klmMatrix] using congrArg (fun M => M 0 2) heq
  have hv : v = b := by
    apply (reeTheta n).injective
    have hh := congrArg (fun M => M 2 5) heq
    simpa [klmMatrix, ht, hu] using hh
  exact Prod.ext ht (Prod.ext hu hv)

/-- A matrix-valued homomorphism in the already formalized tower convention. -/
noncomputable def klmWildMatrixHom (n : ℕ) :
    ThreeGroup n (ReeField n) →* Matrix (Fin 7) (Fin 7) (ReeField n) where
  toFun g := klmMatrix n (klmCoordinates n g).1 (klmCoordinates n g).2.1 (klmCoordinates n g).2.2
  map_one' := by simpa [klmCoordinates] using klmMatrix_zero n
  map_mul' x y := by
    rw [klmCoordinates_mul]
    exact (klmMatrix_mul n _ _ _ _ _ _).symm

theorem klmWildMatrixHom_injective (n : ℕ) : Function.Injective (klmWildMatrixHom n) :=
  (klmMatrix_injective n).comp (klmCoordinates n).injective

/-- The inverse is supplied by the proved wild-group law. -/
noncomputable def klmWildGL (n : ℕ) : ThreeGroup n (ReeField n) →* GL (Fin 7) (ReeField n) :=
  (klmWildMatrixHom n).toHomUnits

@[simp] theorem klmWildGL_val (n : ℕ) (g : ThreeGroup n (ReeField n)) :
    (klmWildGL n g : Matrix (Fin 7) (Fin 7) (ReeField n)) = klmWildMatrixHom n g := rfl

theorem klmWildGL_injective (n : ℕ) : Function.Injective (klmWildGL n) := by
  intro g h heq
  exact klmWildMatrixHom_injective n (congrArg Units.val heq)

end Ree
