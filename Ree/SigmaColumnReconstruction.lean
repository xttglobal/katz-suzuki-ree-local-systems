/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatLastColumn

@[expose] public noncomputable section

namespace Ree

/-- Reconstruct the matrix using two coordinates and its last column.
This form avoids nested high-degree norm polynomials in factorization. -/
def sigmaColumnMatrix (n : ℕ) (a b : ReeField n) (s : Fin 7 → ReeField n) :
    Matrix (Fin 7) (Fin 7) (ReeField n) :=
  let A := reeTitsTheta n a
  !![1,a,-b,s 3,-s 2-a*s 3,A*s 2-b*s 3-s 1,s 0;
     0,1,A,s 4,s 3-a*s 4,-b*s 4-A*s 3,s 1;
     0,0,1,a,-a^2,-a*b-s 3,s 2;
     0,0,0,1,a,b,s 3;
     0,0,0,0,1,-A,s 4;
     0,0,0,0,0,1,s 5;
     0,0,0,0,0,0,s 6]

theorem klmSigmaMatrix_from_column (n : ℕ) (a b c : ReeField n) :
    klmSigmaMatrix n a b c =
      sigmaColumnMatrix n a b (fun i => klmSigmaMatrix n a b c i 6) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaColumnMatrix, klmSigmaMatrix_eq] <;> ring_char3

theorem klmSigmaInverse_from_column (n : ℕ) (a b c : ReeField n) :
    klmSigmaInverse n a b c =
      sigmaColumnMatrix n (-a) (-b-a*reeTitsTheta n a)
        (fun i => klmSigmaInverse n a b c i 6) :=
  klmSigmaMatrix_from_column n (-a) (-b-a*reeTitsTheta n a)
    (-c+a^2*reeTitsTheta n a-a*b)

theorem bruhatLeft_matrix_reduced (n : ℕ) (a b c : ReeField n)
    (hN : klmSigmaMatrix n a b c 0 6 ≠ 0) :
    let L := bruhatLeft n a b c
    klmSigmaMatrix n L.1 L.2.1 L.2.2 =
      sigmaColumnMatrix n L.1 L.2.1
        (fun i => klmSigmaMatrix n a b c i.rev 6 / klmSigmaMatrix n a b c 0 6) := by
  dsimp only
  rw [klmSigmaMatrix_from_column]
  congr 1
  funext i
  exact bruhatLeft_column n a b c hN i

theorem bruhatRight_inverse_reduced (n : ℕ) (a b c : ReeField n)
    (hN : klmSigmaMatrix n a b c 0 6 ≠ 0) :
    let R := bruhatRight n a b c
    klmSigmaInverse n R.1 R.2.1 R.2.2 =
      sigmaColumnMatrix n (-R.1) (-R.2.1-R.1*reeTitsTheta n R.1)
        (fun i => klmSigmaInverse n a b c i.rev 6 / klmSigmaMatrix n a b c 0 6) := by
  dsimp only
  rw [klmSigmaInverse_from_column]
  congr 1
  funext i
  exact bruhatRight_inverse_column n a b c hN i

end Ree
