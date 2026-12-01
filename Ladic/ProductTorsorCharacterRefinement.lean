/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProductTorsorDeckMapIso
public import Ladic.CharacterRefinementIso
public import Ladic.CharacterRatioUnitIso

/-! Characters on two finite torsors are compared on their product
torsor, retaining its proved deck map and covering. -/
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

theorem productTorsor_coversTop
    (hU : (ProEt.topology X).CoversTop (fun _ : Unit => U))
    (hV : (ProEt.topology X).CoversTop (fun _ : Unit => V)) :
    (ProEt.topology X).CoversTop (fun _ : Unit => U ⨯ V) := by
  have h := coversTop_product hU hV
  intro W
  apply (ProEt.topology X).superset_covering _ (h W)
  rintro T f ⟨ij, ⟨g⟩⟩
  exact ⟨(), ⟨g⟩⟩

def productTorsorFirstCharacterIso (χ : G →* Kˣ)
    (hU : (ProEt.topology X).CoversTop (fun _ : Unit => U))
    (hV : (ProEt.topology X).CoversTop (fun _ : Unit => V)) :
    characterSheaf a χ ≅
      characterSheaf (productTorsorDeckAction a b) (χ.comp (MonoidHom.fst G H)) := by
  letI := productTorsorDeckMap_isIso a b
  exact characterRefinementIso (productTorsorDeckAction a b) a (MonoidHom.fst G H) χ
    prod.fst (fun gh => productTorsorDeckAction_fst a b gh) (productTorsor_coversTop hU hV)

def productTorsorSecondCharacterIso (ψ : H →* Kˣ)
    (hU : (ProEt.topology X).CoversTop (fun _ : Unit => U))
    (hV : (ProEt.topology X).CoversTop (fun _ : Unit => V)) :
    characterSheaf b ψ ≅
      characterSheaf (productTorsorDeckAction a b) (ψ.comp (MonoidHom.snd G H)) := by
  letI := productTorsorDeckMap_isIso a b
  exact characterRefinementIso (productTorsorDeckAction a b) b (MonoidHom.snd G H) ψ
    prod.snd (fun gh => productTorsorDeckAction_snd a b gh) (productTorsor_coversTop hU hV)

def productTorsorCharacterRatioUnitIso (χ : G →* Kˣ) (ψ : H →* Kˣ)
    (hU : (ProEt.topology X).CoversTop (fun _ : Unit => U))
    (hV : (ProEt.topology X).CoversTop (fun _ : Unit => V))
    (e : characterSheaf a χ ≅ characterSheaf b ψ) :
    characterSheaf (productTorsorDeckAction a b)
      ((χ.comp (MonoidHom.fst G H)) * (ψ.comp (MonoidHom.snd G H))⁻¹) ≅
        SheafOfModules.unit (coefficientRing X K) := by
  letI := productTorsorDeckMap_isIso a b
  exact characterRatioUnitIso (productTorsorDeckAction a b) _ _
    (productTorsor_coversTop hU hV)
    ((productTorsorFirstCharacterIso a b χ hU hV).symm ≪≫ e ≪≫
      productTorsorSecondCharacterIso a b ψ hU hV)

end Ladic
