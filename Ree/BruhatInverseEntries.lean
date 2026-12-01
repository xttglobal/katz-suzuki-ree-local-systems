/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatCore

@[expose] public noncomputable section

namespace Ree

def klmSigmaInverseEntries (n : ℕ) (a b c : ReeField n) :
    Matrix (Fin 7) (Fin 7) (ReeField n) :=
    let A := reeTitsTheta n a
    let B := reeTitsTheta n b
    let C := reeTitsTheta n c
    !![1,-a,A*a+b,-a*b+c,A*a^3+B-a^2*b-a*c,
        -A^2*a^3+A*B-A*a^2*b-A*a*c+C-b*c,
        A^2*a^4-A*a^3*b-B*b+C*a-a*b*c-c^2;
       0,1,-A,-b,a*b+c,A*a*b+A*c-b^2,-A^2*a^3-C-a*b^2-b*c;
       0,0,1,-a,-a^2,-A*a^2-c,-A*a^3-B-a*c;
       0,0,0,1,-a,-A*a-b,-a*b+c;
       0,0,0,0,1,A,-b;
       0,0,0,0,0,1,a;
       0,0,0,0,0,0,1]

private theorem inverse_row0 (n : ℕ) (a b c : ReeField n) :
    klmSigmaInverse n a b c 0 = klmSigmaInverseEntries n a b c 0 := by
  funext j
  fin_cases j <;>
    simp [klmSigmaInverse, klmSigmaMatrix_eq, klmSigmaInverseEntries,
      map_neg, map_sub, map_add, map_mul, map_pow] <;>
    ring_char3

private theorem inverse_row1 (n : ℕ) (a b c : ReeField n) :
    klmSigmaInverse n a b c 1 = klmSigmaInverseEntries n a b c 1 := by
  funext j
  fin_cases j <;>
    simp [klmSigmaInverse, klmSigmaMatrix_eq, klmSigmaInverseEntries,
      map_neg, map_sub, map_add, map_mul, map_pow] <;>
    ring_char3

private theorem inverse_row2 (n : ℕ) (a b c : ReeField n) :
    klmSigmaInverse n a b c 2 = klmSigmaInverseEntries n a b c 2 := by
  funext j
  fin_cases j <;>
    simp [klmSigmaInverse, klmSigmaMatrix_eq, klmSigmaInverseEntries,
      map_neg, map_sub, map_add, map_mul, map_pow] <;>
    ring_char3

private theorem inverse_row3 (n : ℕ) (a b c : ReeField n) :
    klmSigmaInverse n a b c 3 = klmSigmaInverseEntries n a b c 3 := by
  funext j
  fin_cases j <;>
    simp [klmSigmaInverse, klmSigmaMatrix_eq, klmSigmaInverseEntries,
      map_neg, map_sub, map_add, map_mul, map_pow] <;>
    ring_char3

private theorem inverse_row4 (n : ℕ) (a b c : ReeField n) :
    klmSigmaInverse n a b c 4 = klmSigmaInverseEntries n a b c 4 := by
  funext j
  fin_cases j <;>
    simp [klmSigmaInverse, klmSigmaMatrix_eq, klmSigmaInverseEntries,
      map_neg, map_sub, map_add, map_mul, map_pow]

private theorem inverse_row5 (n : ℕ) (a b c : ReeField n) :
    klmSigmaInverse n a b c 5 = klmSigmaInverseEntries n a b c 5 := by
  funext j
  fin_cases j <;>
    simp [klmSigmaInverse, klmSigmaMatrix_eq, klmSigmaInverseEntries,
      map_neg, map_sub, map_add, map_mul, map_pow]

private theorem inverse_row6 (n : ℕ) (a b c : ReeField n) :
    klmSigmaInverse n a b c 6 = klmSigmaInverseEntries n a b c 6 := by
  funext j
  fin_cases j <;>
    simp [klmSigmaInverse, klmSigmaMatrix_eq, klmSigmaInverseEntries]

theorem klmSigmaInverse_eq (n : ℕ) (a b c : ReeField n) :
    klmSigmaInverse n a b c =
    let A := reeTitsTheta n a
    let B := reeTitsTheta n b
    let C := reeTitsTheta n c
    !![1,-a,A*a+b,-a*b+c,A*a^3+B-a^2*b-a*c,
        -A^2*a^3+A*B-A*a^2*b-A*a*c+C-b*c,
        A^2*a^4-A*a^3*b-B*b+C*a-a*b*c-c^2;
       0,1,-A,-b,a*b+c,A*a*b+A*c-b^2,-A^2*a^3-C-a*b^2-b*c;
       0,0,1,-a,-a^2,-A*a^2-c,-A*a^3-B-a*c;
       0,0,0,1,-a,-A*a-b,-a*b+c;
       0,0,0,0,1,A,-b;
       0,0,0,0,0,1,a;
       0,0,0,0,0,0,1] := by
  change klmSigmaInverse n a b c = klmSigmaInverseEntries n a b c
  funext i
  fin_cases i
  · exact inverse_row0 n a b c
  · exact inverse_row1 n a b c
  · exact inverse_row2 n a b c
  · exact inverse_row3 n a b c
  · exact inverse_row4 n a b c
  · exact inverse_row5 n a b c
  · exact inverse_row6 n a b c

end Ree
