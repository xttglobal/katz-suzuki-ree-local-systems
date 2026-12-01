/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProductTorsorDeckAction
public import Ladic.CofanProductCompositeColimit
public import Ladic.TorsorSplitting

/-! Splitting both torsors gives the iterated product deck cofan. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {U V : X.ProEt} {G H : Type u}
  [Group G] [Group H] [Finite G] [Finite H]
  (a : G →* Aut U) (b : H →* Aut V)

def productTorsorLocalDeckCofan : Cofan (fun _ : G × H => (U ⨯ V).left) :=
  Cofan.mk (U ⨯ (V ⨯ (U ⨯ V))).left (fun gh =>
    (localDeckGraph b (prod.snd : U ⨯ V ⟶ V) gh.2).left ≫
      (localDeckGraph a ((prod.snd : V ⨯ (U ⨯ V) ⟶ U ⨯ V) ≫ prod.fst) gh.1).left)

def productTorsorLocalDeckCofanIsColimit
    [IsIso (proetaleDeckMap a)] [IsIso (proetaleDeckMap b)] :
    IsColimit (productTorsorLocalDeckCofan a b) :=
  cofanProductCompositeIsColimit
    (localDeckCofan a ((prod.snd : V ⨯ (U ⨯ V) ⟶ U ⨯ V) ≫ prod.fst))
    (localDeckCofanIsColimit a _)
    (fun h => (localDeckGraph b (prod.snd : U ⨯ V ⟶ V) h).left)
    (localDeckCofanIsColimit b _)

end Ladic
