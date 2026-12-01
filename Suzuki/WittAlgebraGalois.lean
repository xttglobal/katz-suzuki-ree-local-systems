/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittAlgebraField
import Suzuki.WittDeck
import Mathlib.FieldTheory.Galois.Basic

/-! For an irreducible first equation, the proved degree-four Witt
field extension is Galois and the constant cyclic deck action is its
entire Galois group.
-/

namespace Suzuki

variable {K : Type*} [Field K] [CharP K 2]
  (f : W₂ K) [Fact (Irreducible (asPolynomial (f.coeff 0)))]

attribute [local instance] wittAlgebraField

theorem wittAlgebra_aut_card : Nat.card (WittAlgebra f ≃ₐ[K] WittAlgebra f) = 4 := by
  apply le_antisymm
  · simpa only [Nat.card_eq_fintype_card, wittAlgebra_finrank] using
      (AlgEquiv.card_le (F := K) (K := WittAlgebra f))
  · have hh := Nat.card_le_card_of_injective (wittCyclicAction f) (wittCyclicAction_injective f)
    simpa only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] using hh

theorem wittAlgebra_isGalois : IsGalois K (WittAlgebra f) := by
  apply IsGalois.of_card_aut_eq_finrank
  rw [wittAlgebra_aut_card, wittAlgebra_finrank]

theorem wittCyclicAction_bijective : Function.Bijective (wittCyclicAction f) := by
  apply (wittCyclicAction_injective f).bijective_of_nat_card_le
  rw [wittAlgebra_aut_card]
  simp only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, le_refl]

noncomputable def wittCyclicGaloisEquiv :
    Multiplicative (ZMod 4) ≃* (WittAlgebra f ≃ₐ[K] WittAlgebra f) :=
  MulEquiv.ofBijective (wittCyclicAction f) (wittCyclicAction_bijective f)

theorem wittCyclicGaloisEquiv_apply (d : Multiplicative (ZMod 4)) :
    wittCyclicGaloisEquiv f d = wittCyclicAction f d := rfl

end Suzuki
