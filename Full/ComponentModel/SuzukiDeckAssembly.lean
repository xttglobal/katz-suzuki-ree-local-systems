/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiDeck
import Full.ComponentModel.SuzukiAssembly

/-! # `leafDeck` fixes `suzukiInfinityPt`

At `K = GeometricConstants`, `Deck.infinityPt n` is `Assembly.suzukiInfinityPt n` (`rfl`).
-/
noncomputable section
namespace Suzuki.ComponentModel.Deck
open Suzuki CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (n : ℕ)

theorem infinityPt_eq_suzukiInfinityPt :
    infinityPt (K := GeometricConstants) n = Suzuki.ComponentModel.Assembly.suzukiInfinityPt n :=
  rfl

theorem leafDeck_suzukiInfinityPt (σ : Nu.LA GeometricConstants n ≃ₐ[GeometricConstants]
      Nu.LA GeometricConstants n) :
    Suzuki.ComponentModel.Assembly.suzukiInfinityPt n ≫ (leafDeck n σ).hom =
      Suzuki.ComponentModel.Assembly.suzukiInfinityPt n :=
  leafDeck_infinity n σ

end Suzuki.ComponentModel.Deck

#print axioms Suzuki.ComponentModel.Deck.infinityPt_eq_suzukiInfinityPt
#print axioms Suzuki.ComponentModel.Deck.leafDeck_suzukiInfinityPt
