/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeSchemeCommutingProjectionStructuralBaseChange
import Ladic.KummerSheafStructure

/-! Scheme automorphisms over a projection act on its pushed-forward
structural ring and unit sheaves. The endomorphisms are independently
scheme appLE on the original inverse opens. -/
noncomputable section
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

private theorem overProjectionOpen {Y X : Scheme.{u}}
    (p : Y ⟶ X) (b : Y ⟶ Y) (hb : b ≫ p=p) (U : X.Opens) :
    p ⁻¹ᵁ U ≤ b ⁻¹ᵁ (p ⁻¹ᵁ U) := by
  intro y hy
  have h := congrArg (fun q : Y ⟶ X => q y) hb
  change p (b y)=p y at h
  change p (b y) ∈ U
  exact h.symm ▸ hy

variable {Y X : Scheme.{u}} (p : Y ⟶ X) (b : Y ⟶ Y) (hb : b ≫ p=p)

def nativeSchemeOverProjectionStructuralEnd :
    (TopCat.Sheaf.pushforward CommRingCat.{u} p.base).obj Y.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat.{u} p.base).obj Y.sheaf where
  hom := {
    app U := b.appLE (p ⁻¹ᵁ U.unop) (p ⁻¹ᵁ U.unop) (overProjectionOpen p b hb U.unop)
    naturality {U V} i := by
      change Y.presheaf.map ((Opens.map p.base).map i.unop).op ≫
          b.appLE (p ⁻¹ᵁ V.unop) (p ⁻¹ᵁ V.unop) _ =
        b.appLE (p ⁻¹ᵁ U.unop) (p ⁻¹ᵁ U.unop) _ ≫
          Y.presheaf.map ((Opens.map p.base).map i.unop).op
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map] }

def nativeSchemeOverProjectionUnitEnd :
    (TopCat.Sheaf.pushforward Ab.{u} p.base).obj (ringUnitsSheaf Y.sheaf) ⟶
      (TopCat.Sheaf.pushforward Ab.{u} p.base).obj (ringUnitsSheaf Y.sheaf) :=
  ⟨Functor.whiskerRight (nativeSchemeOverProjectionStructuralEnd p b hb).hom
    ringUnitsAdditiveFunctor⟩

theorem nativeSchemeOverProjectionUnitEnd_sections (U : X.Opens)
    (z : Γ(Y,p ⁻¹ᵁ U)ˣ) :
    (nativeSchemeOverProjectionUnitEnd p b hb).hom.app (op U) (Additive.ofMul z) =
      Additive.ofMul (Units.map
        (b.appLE (p ⁻¹ᵁ U) (p ⁻¹ᵁ U) (overProjectionOpen p b hb U)).hom.toMonoidHom z) := rfl

end Ladic
