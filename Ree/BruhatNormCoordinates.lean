/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatLeftEntries
public import Ree.NormInversion

@[expose] public noncomputable section

namespace Ree

theorem klmSigma_corner_norm (n : ℕ) (a b c : ReeField n) :
    klmSigmaMatrix n a b c 0 6 = -reeNorm n a (b+a*reeTitsTheta n a) (c-a*b) := by
  simp [klmSigmaMatrix_eq, reeNorm, map_add, map_sub, map_mul, reeTitsTheta_twice]
  ring_char3

theorem klmSigma_entry26_normU (n : ℕ) (a b c : ReeField n) :
    klmSigmaMatrix n a b c 2 6 = reeNormU n a (b+a*reeTitsTheta n a) (c-a*b) := by
  simp [klmSigmaMatrix_eq, reeNormU, map_add, map_mul, reeTitsTheta_twice]
  ring_char3

theorem klmSigma_entry16_normV (n : ℕ) (a b c : ReeField n) :
    klmSigmaMatrix n a b c 1 6 = -reeNormV n a (b+a*reeTitsTheta n a) (c-a*b) := by
  simp [klmSigmaMatrix_eq, reeNormV, map_add, map_sub, map_mul, reeTitsTheta_twice]
  ring_char3

end Ree
