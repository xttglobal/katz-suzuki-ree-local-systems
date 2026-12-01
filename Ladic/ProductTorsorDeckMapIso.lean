/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProductTorsorLocalDeckColimit
public import Ladic.CofanIsoTransportColimit

/-! The original canonical deck map for the product torsor is invertible,
using the iterated deck coproduct and native product associator. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {U V : X.ProEt} {G H : Type u}
  [Group G] [Group H] [Finite G] [Finite H]
  (a : G →* Aut U) (b : H →* Aut V)
  [IsIso (proetaleDeckMap a)] [IsIso (proetaleDeckMap b)]

def productTorsorCanonicalDeckCofanIsColimit :
    IsColimit (Cofan.mk ((U ⨯ V) ⨯ (U ⨯ V)).left
      (fun gh : G × H => (prod.lift (𝟙 (U ⨯ V))
        (productTorsorDeckAction a b gh).inv).left)) := by
  let F := ProEt.forget X ⋙ Over.forget X
  apply cofanIsoTransportIsColimit
    (productTorsorLocalDeckCofan a b) (productTorsorLocalDeckCofanIsColimit a b)
    _ (F.mapIso (Limits.prod.associator U V (U ⨯ V)))
    (fun gh => F.mapIso (productTorsorDeckAction a b gh).symm)
  intro gh
  have hp : prod.lift (𝟙 (U ⨯ V)) (productTorsorDeckAction a b gh).inv ≫
      (Limits.prod.associator U V (U ⨯ V)).hom =
    (productTorsorDeckAction a b gh).inv ≫
      localDeckGraph b (prod.snd : U ⨯ V ⟶ V) gh.2 ≫
        localDeckGraph a ((prod.snd : V ⨯ (U ⨯ V) ⟶ U ⨯ V) ≫ prod.fst) gh.1 := by
    apply prod.hom_ext
    · simp [Limits.prod.associator, localDeckGraph, productTorsorDeckAction, Category.assoc]
    · apply prod.hom_ext <;>
        simp [Limits.prod.associator, localDeckGraph, productTorsorDeckAction, Category.assoc]
  change (prod.lift (𝟙 (U ⨯ V)) (productTorsorDeckAction a b gh).inv).left ≫
      (Limits.prod.associator U V (U ⨯ V)).hom.left =
    (productTorsorDeckAction a b gh).inv.left ≫
      (localDeckGraph b (prod.snd : U ⨯ V ⟶ V) gh.2).left ≫
        (localDeckGraph a ((prod.snd : V ⨯ (U ⨯ V) ⟶ U ⨯ V) ≫ prod.fst) gh.1).left
  exact congrArg (fun k : U ⨯ V ⟶ U ⨯ (V ⨯ (U ⨯ V)) => k.left) hp

theorem productTorsorDeckMap_isIso : IsIso (proetaleDeckMap (productTorsorDeckAction a b)) :=
  (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).mp
    ⟨productTorsorCanonicalDeckCofanIsColimit a b⟩

end Ladic
