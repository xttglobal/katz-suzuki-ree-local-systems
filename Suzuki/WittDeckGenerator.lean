/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittDeck

/-! Coordinate formulas for translation by the constant Witt vector
`[1,0]`, including the nontrivial carry in the second coordinate.
-/

namespace Suzuki

variable {A : Type*} [CommRing A] [Nontrivial A] [CharP A 2]

theorem wittDeckGenerator_zero (f : W₂ A) :
    wittDeckEquiv f (W₂.pair 1 0) (wittGeneratorZero f) = wittGeneratorZero f + 1 := by
  have hh := wittDeckEquiv_universal f (W₂.pair 1 0)
  rw [wittUniversal] at hh
  simp only [wittConstant, W₂.map_pair, map_one, map_zero, W₂.pair_add_charTwo,
    add_zero, mul_one] at hh
  exact congrArg (fun w : W₂ (WittAlgebra f) => w.coeff 0) hh

theorem wittDeckGenerator_one (f : W₂ A) :
    wittDeckEquiv f (W₂.pair 1 0) (wittGeneratorOne f) =
      wittGeneratorOne f + wittGeneratorZero f := by
  have hh := wittDeckEquiv_universal f (W₂.pair 1 0)
  rw [wittUniversal] at hh
  simp only [wittConstant, W₂.map_pair, map_one, map_zero, W₂.pair_add_charTwo,
    add_zero, mul_one] at hh
  exact congrArg (fun w : W₂ (WittAlgebra f) => w.coeff 1) hh

end Suzuki
