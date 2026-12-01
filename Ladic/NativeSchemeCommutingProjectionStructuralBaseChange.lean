/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeSchemeIdentityBaseProjection

/-! A commuting scheme square gives the original structural coefficient
map on the projection's structural pushforward. Its maps are scheme
appLE on the original inverse opens. -/
noncomputable section
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

private theorem projectedBaseChangeOpen {Y X : Scheme.{u}}
    (p : Y ⟶ X) (a : X ⟶ X) (b : Y ⟶ Y) (hb : b ≫ p = p ≫ a)
    (U : X.Opens) : p ⁻¹ᵁ (a ⁻¹ᵁ U) ≤ b ⁻¹ᵁ (p ⁻¹ᵁ U) := by
  intro y hy
  have h := congrArg (fun c : Y ⟶ X => c y) hb
  change p (b y) = a (p y) at h
  change p (b y) ∈ U
  exact h.symm ▸ hy

private theorem appLE_congr {Y X : Scheme.{u}}
    (p q : Y ⟶ X) (h : p = q) (U : X.Opens) (V : Y.Opens)
    (hV : V ≤ p ⁻¹ᵁ U) (hV' : V ≤ q ⁻¹ᵁ U) :
    p.appLE U V hV = q.appLE U V hV' := by
  subst q
  rfl

private theorem appLE_preimage {Y X : Scheme.{u}} (p : Y ⟶ X) (U : X.Opens) :
    p.appLE U (p ⁻¹ᵁ U) le_rfl = p.app U := by
  change p.app U ≫ Y.presheaf.map (𝟙 (op (p ⁻¹ᵁ U))) = p.app U
  rw [Y.presheaf.map_id]
  exact Category.comp_id _

variable {Y X : Scheme.{u}} (p : Y ⟶ X) (a : X ⟶ X) (b : Y ⟶ Y)
  (hb : b ≫ p = p ≫ a)

def nativeSchemeCommutingProjectionStructuralBaseChange :
    (TopCat.Sheaf.pushforward CommRingCat.{u} p.base).obj Y.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat.{u} a.base).obj
        ((TopCat.Sheaf.pushforward CommRingCat.{u} p.base).obj Y.sheaf) where
  hom := {
    app U := b.appLE (p ⁻¹ᵁ U.unop) (p ⁻¹ᵁ (a ⁻¹ᵁ U.unop))
      (projectedBaseChangeOpen p a b hb U.unop)
    naturality {U V} i := by
      change Y.presheaf.map ((Opens.map p.base).map i.unop).op ≫
          b.appLE (p ⁻¹ᵁ V.unop) (p ⁻¹ᵁ (a ⁻¹ᵁ V.unop)) _ =
        b.appLE (p ⁻¹ᵁ U.unop) (p ⁻¹ᵁ (a ⁻¹ᵁ U.unop)) _ ≫
          Y.presheaf.map ((Opens.map p.base).map ((Opens.map a.base).map i.unop)).op
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map] }

theorem nativeSchemeCommutingProjectionStructuralBaseChange_constants (U : X.Opens) :
    p.app U ≫ (nativeSchemeCommutingProjectionStructuralBaseChange p a b hb).hom.app (op U) =
      a.app U ≫ p.app (a ⁻¹ᵁ U) := by
  let V := p ⁻¹ᵁ (a ⁻¹ᵁ U)
  have hV : V ≤ b ⁻¹ᵁ (p ⁻¹ᵁ U) := projectedBaseChangeOpen p a b hb U
  change p.app U ≫ b.appLE (p ⁻¹ᵁ U) V hV = a.app U ≫ p.app (a ⁻¹ᵁ U)
  calc
    _ = (b ≫ p).appLE U V hV := (Scheme.Hom.comp_appLE b p U V hV).symm
    _ = (p ≫ a).appLE U V le_rfl := appLE_congr (b ≫ p) (p ≫ a) hb U V hV le_rfl
    _ = a.app U ≫ p.appLE (a ⁻¹ᵁ U) V le_rfl := Scheme.Hom.comp_appLE p a U V le_rfl
    _ = _ := congrArg (fun c => a.app U ≫ c) (appLE_preimage p (a ⁻¹ᵁ U))

end Ladic
