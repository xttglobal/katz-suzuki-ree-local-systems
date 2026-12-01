/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatLeftColumn

@[expose] public noncomputable section

namespace Ree

/-- The first column of the cleared Bruhat identity follows from norm inversion. -/
theorem bruhat_column0 (n : ℕ) (a b c N : ReeField n)
    (hN : N ≠ 0) (hNeq : N = klmSigmaMatrix n a b c 0 6) (i : Fin 7) :
    bruhatEntry n a b c N i 0 := by
  have hcorner : klmSigmaMatrix n a b c 0 6 ≠ 0 := hNeq ▸ hN
  have hcol (x y z : ReeField n) (k : Fin 7) :
      klmSigmaInverse n x y z k 0 = if k = 0 then 1 else 0 := by
    fin_cases k <;> simp [klmSigmaInverse_eq]
  dsimp only [bruhatEntry]
  simp only [hcol, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change klmSigmaMatrix n a b c i.rev 6 =
    -klmSigmaMatrix n (bruhatLeft n a b c).1 (bruhatLeft n a b c).2.1
      (bruhatLeft n a b c).2.2 i 6 * (-N)
  rw [bruhatLeft_column n a b c hcorner i, ← hNeq]
  field_simp

end Ree
