/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatTorus

@[expose] public noncomputable section

/-! # Frobenius coordinates for the concrete Bruhat parameters -/

namespace Ree

open Matrix

@[simp] theorem reeTheta_titsTheta (n : ℕ) (a : ReeField n) :
    reeTheta n (reeTitsTheta n a) = a := by
  simp [reeTitsTheta_apply, map_pow]

noncomputable def klmSigmaMatrix (n : ℕ) (a b c : ReeField n) :
    Matrix (Fin 7) (Fin 7) (ReeField n) :=
  klmMatrix n (reeTitsTheta n a) (reeTitsTheta n b) (reeTitsTheta n c)

theorem klmSigmaMatrix_eq (n : ℕ) (a b c : ReeField n) :
    klmSigmaMatrix n a b c =
    let A := reeTitsTheta n a
    let B := reeTitsTheta n b
    let C := reeTitsTheta n c
    !![1,a,-b,a*b-c,-B-a^3*A-a*c,-C-b*c-a^3*A^2-a*b^2,
        a*C-b*B+a^4*A^2-c^2-a^3*A*b-a*b*c;
       0,1,A,b+a*A,-a^2*A-c,-b^2+a*A*b+A*c,
        C+A*B-a^2*A*b-b*c-a^3*A^2-a*A*c;
       0,0,1,a,-a^2,c+a*b,B+a^3*A-a*c-a^2*b;
       0,0,0,1,a,b,a*b-c;
       0,0,0,0,1,-A,b+a*A;
       0,0,0,0,0,1,-a;
       0,0,0,0,0,0,1] := by
  simp [klmSigmaMatrix, klmMatrix]

noncomputable def klmSigmaGL (n : ℕ) (a b c : ReeField n) : GL (Fin 7) (ReeField n) :=
  klmWildGL n ((klmCoordinates n).symm (reeTitsTheta n a, reeTitsTheta n b, reeTitsTheta n c))

@[simp] theorem klmSigmaGL_val (n : ℕ) (a b c : ReeField n) :
    (klmSigmaGL n a b c : Matrix (Fin 7) (Fin 7) (ReeField n)) = klmSigmaMatrix n a b c := by
  simp [klmSigmaGL, klmWildMatrixHom, klmSigmaMatrix]

theorem klmSigmaMatrix_corner_eq_zero_iff (n : ℕ) (a b c : ReeField n) :
    klmSigmaMatrix n a b c 0 6 = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  simp [klmSigmaMatrix, klm_corner_eq_zero_iff]

/-- The left factor's three Frobenius coordinates, read from the last column. -/
noncomputable def bruhatLeft (n : ℕ) (a b c : ReeField n) : ReeField n × ReeField n × ReeField n :=
  let M := klmSigmaMatrix n a b c
  let N := M 0 6
  let x := -M 1 6 / N
  let y := M 2 6 / N - x*reeTitsTheta n x
  (x,y,x*y-M 0 3/N)

/-- The right factor's three Frobenius coordinates, read from the first row. -/
noncomputable def bruhatRight (n : ℕ) (a b c : ReeField n) : ReeField n × ReeField n × ReeField n :=
  let M := klmSigmaMatrix n a b c
  let N := M 0 6
  let x := M 0 5 / N
  let y := -M 0 4 / N
  (x,y,x*y-M 0 3/N)

theorem klmSigmaGL_mem_borel (n : ℕ) (a b c : ReeField n) :
    klmSigmaGL n a b c ∈ matrixBorelCell n := klmWild_mem_matrixBorelCell n _

end Ree
