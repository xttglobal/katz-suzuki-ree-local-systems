/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.KummerSheafStructure
import Mathlib.AlgebraicGeometry.Scheme

/-! A scheme end fixing all original points has a structural-sheaf
endomorphism, defined by original appLE maps on unchanged opens. Its unit
map retains these exact original section maps. -/
noncomputable section
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {W : Scheme.{u}} (a : W ⟶ W) (ha : ∀ x : W, a x = x)

private theorem nativeIdentityBaseOpen (ha : ∀ x : W, a x = x)
    (U : W.Opens) : U ≤ a ⁻¹ᵁ U := by
  intro x hx
  change a x ∈ U
  exact (ha x).symm ▸ hx

def nativeSchemeIdentityBaseStructuralEnd : W.sheaf ⟶ W.sheaf where
  hom := {
    app U := a.appLE U.unop U.unop (nativeIdentityBaseOpen a ha U.unop)
    naturality {U V} i := by
      change W.presheaf.map i ≫ a.appLE V.unop V.unop
          (nativeIdentityBaseOpen a ha V.unop) =
        a.appLE U.unop U.unop (nativeIdentityBaseOpen a ha U.unop) ≫ W.presheaf.map i
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map] }

def nativeSchemeIdentityBaseUnitEnd : ringUnitsSheaf W.sheaf ⟶ ringUnitsSheaf W.sheaf :=
  ⟨Functor.whiskerRight (nativeSchemeIdentityBaseStructuralEnd a ha).hom ringUnitsAdditiveFunctor⟩

theorem nativeSchemeIdentityBaseStructuralEnd_top :
    (nativeSchemeIdentityBaseStructuralEnd a ha).hom.app (op ⊤) = a.appTop := by
  change a.appLE ⊤ ⊤ _ = a.appTop
  change a.appTop ≫ W.presheaf.map (𝟙 (op (⊤ : W.Opens))) = a.appTop
  rw [W.presheaf.map_id]
  exact Category.comp_id _

theorem nativeSchemeIdentityBaseStructuralEnd_base (ha : ∀ x : W, a x = x) :
    a.base = 𝟙 _ := by
  ext x
  exact ha x

end Ladic
