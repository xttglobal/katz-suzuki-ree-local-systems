/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatInverseEntries

@[expose] public noncomputable section

namespace Ree

theorem bruhatLeft_matrix (n : ℕ) (a b c : ReeField n) :
    let M := klmSigmaMatrix n a b c
    let N := M 0 6
    let L := bruhatLeft n a b c
    klmSigmaMatrix n L.1 L.2.1 L.2.2 =
      klmSigmaInverse n (M 1 6/N) (-M 2 6/N)
        ((M 1 6/N)*(-M 2 6/N)+M 0 3/N) := by
  dsimp only
  unfold bruhatLeft klmSigmaInverse
  dsimp only
  congr 1 <;> simp only [neg_div, map_neg] <;>
    ring_char3

end Ree
