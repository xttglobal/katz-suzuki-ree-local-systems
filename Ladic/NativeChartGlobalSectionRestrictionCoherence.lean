/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Global-section restriction coherence and the top-open structure map,
isolated before specialization to an affine chart. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeRestrictedGlobalSection_restrict {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules)
    (V : X.Opens) (s : Γ(M, ⊤)) :
    (M.restrict f).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
        (M.presheaf.map (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op s) =
      M.presheaf.map (homOfLE (le_top : f ''ᵁ V ≤ ⊤)).op s := by
  change M.presheaf.map (homOfLE (f.image_mono (le_top : V ≤ ⊤))).op
    (M.presheaf.map (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op s) = _
  have h : M.presheaf.map (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op ≫
      M.presheaf.map (homOfLE (f.image_mono (le_top : V ≤ ⊤))).op =
      M.presheaf.map (homOfLE (le_top : f ''ᵁ V ≤ ⊤)).op := by
    rw [← Functor.map_comp]
    rfl
  exact ConcreteCategory.congr_hom h s

theorem nativeTopOpenRingSection {X : Scheme.{u}} (r : Γ(X, ⊤)) :
    (⊤ : X.Opens).ι.appTop r = (⊤ : X.Opens).topIso.inv r := rfl

end Ladic
