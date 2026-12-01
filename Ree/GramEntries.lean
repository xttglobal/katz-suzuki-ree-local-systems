/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OrthogonalForm

@[expose] public noncomputable section

namespace Ree

theorem reeGram_entry {k : Type*} [CommRing k] (i j : Fin 7) :
    reeGramMatrix k i j = if j = i.rev then (if i = 3 then -1 else 1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [reeGramMatrix, Fin.rev]

theorem reeGram_mul_entry {k : Type*} [CommRing k]
    (M : Matrix (Fin 7) (Fin 7) k) (i j : Fin 7) :
    (reeGramMatrix k * M) i j = (if i = 3 then -1 else 1) * M i.rev j := by
  fin_cases i <;> simp [reeGramMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Fin.rev]

theorem mul_reeGram_entry {k : Type*} [CommRing k]
    (M : Matrix (Fin 7) (Fin 7) k) (i j : Fin 7) :
    (M * reeGramMatrix k) i j = M i j.rev * (if j = 3 then -1 else 1) := by
  fin_cases j <;> simp [reeGramMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Fin.rev]

end Ree
