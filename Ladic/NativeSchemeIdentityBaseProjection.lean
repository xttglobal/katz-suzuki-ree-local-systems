/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeSchemeIdentityBaseStructuralEnd

/-! A point-fixing scheme end commuting with an original projection fixes
that projection's section maps. -/
noncomputable section
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

private theorem actualAppLE_congr {Y X : Scheme.{u}} (p q : Y ⟶ X)
    (hp : p = q) (U : X.Opens) (V : Y.Opens)
    (hV : V ≤ p ⁻¹ᵁ U) (hV' : V ≤ q ⁻¹ᵁ U) :
    p.appLE U V hV = q.appLE U V hV' := by
  subst q
  rfl

variable {Y X : Scheme.{u}} (a : Y ⟶ Y) (ha : ∀ y : Y, a y = y)
  (p : Y ⟶ X)

def nativeSchemeIdentityBaseProjectedStructuralEnd :
    (TopCat.Sheaf.pushforward CommRingCat.{u} p.base).obj Y.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat.{u} p.base).obj Y.sheaf :=
  (TopCat.Sheaf.pushforward CommRingCat.{u} p.base).map
    (nativeSchemeIdentityBaseStructuralEnd a ha)

theorem nativeSchemeIdentityBaseProjection_sections (hp : a ≫ p = p)
    (U : X.Opens) :
    p.app U ≫ (nativeSchemeIdentityBaseStructuralEnd a ha).hom.app
        (op (p ⁻¹ᵁ U)) = p.app U := by
  have hV : p ⁻¹ᵁ U ≤ a ⁻¹ᵁ (p ⁻¹ᵁ U) := by
    intro y hy
    change p (a y) ∈ U
    exact (ha y).symm ▸ hy
  change p.app U ≫ a.appLE (p ⁻¹ᵁ U) (p ⁻¹ᵁ U) hV = p.app U
  calc
    _ = (a ≫ p).appLE U (p ⁻¹ᵁ U) hV :=
      (Scheme.Hom.comp_appLE a p U (p ⁻¹ᵁ U) hV).symm
    _ = p.appLE U (p ⁻¹ᵁ U) le_rfl :=
      actualAppLE_congr (a ≫ p) p hp U (p ⁻¹ᵁ U) hV le_rfl
    _ = p.app U := by
      change p.app U ≫ Y.presheaf.map (𝟙 (op (p ⁻¹ᵁ U))) = p.app U
      rw [Y.presheaf.map_id]
      exact Category.comp_id _

theorem nativeSchemeIdentityBaseProjection (hp : a ≫ p = p) :
    (show X.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} p.base).obj Y.sheaf
      from ⟨p.c⟩) ≫ nativeSchemeIdentityBaseProjectedStructuralEnd a ha p =
        (show X.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} p.base).obj Y.sheaf
          from ⟨p.c⟩) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  exact nativeSchemeIdentityBaseProjection_sections a ha p hp U.unop

end Ladic
