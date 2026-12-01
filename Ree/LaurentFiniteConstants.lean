/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentCoordinateEquivariance

@[expose] public section

namespace Ree.LaurentTower

abbrev FiniteConstants (n : ℕ) := GaloisField 3 (2 * n + 1)

noncomputable instance finiteConstantsFintype (n : ℕ) : Fintype (FiniteConstants n) :=
  Fintype.ofFinite _

theorem finiteConstants_card (n : ℕ) : Fintype.card (FiniteConstants n) = q n := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 3 (2 * n + 1) (by omega)

noncomputable def constantEmbedding (n : ℕ) : FiniteConstants n →+* Extension n :=
  (algebraMap (Base n) (Extension n)).comp (finiteConstants n)

theorem constant_pow_q (n : ℕ) (a : FiniteConstants n) :
    constantEmbedding n a ^ q n = constantEmbedding n a := by
  rw [← map_pow, ← finiteConstants_card n, FiniteField.pow_card]

theorem fixed_constant_in_range (n : ℕ) (a : Extension n) (ha : a ^ q n = a) :
    ∃ b : FiniteConstants n, constantEmbedding n b = a :=
  Ladic.finiteField_root_in_range (constantEmbedding n) (by rwa [finiteConstants_card])

end Ree.LaurentTower
