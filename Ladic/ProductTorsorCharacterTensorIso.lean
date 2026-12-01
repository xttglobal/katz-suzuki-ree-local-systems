/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProductTorsorCharacterRefinement
public import Ladic.CoefficientTensorFunctor

/-! Two torsor characters tensor to the product character on their
product torsor, retaining the original coefficient lift. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {U V : X.ProEt} {G H : Type u}
  [Group G] [Group H] [Finite G] [Finite H]
  {K : Type u} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  (a : G →* Aut U) (b : H →* Aut V)
  [IsIso (proetaleDeckMap a)] [IsIso (proetaleDeckMap b)]

def productTorsorCharacterTensorIso (χ : G →* Kˣ) (ψ : H →* Kˣ)
    (hU : (ProEt.topology X).CoversTop (fun _ : Unit => U))
    (hV : (ProEt.topology X).CoversTop (fun _ : Unit => V)) :
    coefficientTensor (characterSheaf a χ) (characterSheaf b ψ) ≅
      liftCoefficientModule (characterSheaf (productTorsorDeckAction a b)
        ((χ.comp (MonoidHom.fst G H)) * (ψ.comp (MonoidHom.snd G H)))) := by
  let t := productTorsorDeckAction a b
  letI := productTorsorDeckMap_isIso a b
  exact (coefficientTensorRightFunctor (characterSheaf b ψ)).mapIso
      (productTorsorFirstCharacterIso a b χ hU hV) ≪≫
    (coefficientTensorLeftFunctor (characterSheaf t (χ.comp (MonoidHom.fst G H)))).mapIso
      (productTorsorSecondCharacterIso a b ψ hU hV) ≪≫
    characterTensorProductIso t _ _ (productTorsor_coversTop hU hV)

end Ladic
