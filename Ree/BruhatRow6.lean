/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.SigmaColumnReconstruction
public import Ree.BruhatColumnZero

@[expose] public noncomputable section

namespace Ree

theorem bruhat_row6 (n : ℕ) (a b c N : ReeField n)
    (hN : N ≠ 0) (hNeq : N = klmSigmaMatrix n a b c 0 6) (j : Fin 7) :
    bruhatEntry n a b c N 6 j := by
  exact bruhat_last_row n a b c N hN hNeq j

end Ree
