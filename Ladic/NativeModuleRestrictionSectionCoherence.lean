/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! The restriction coherence morphisms preserve the restriction of the
same global section. Open equalities are eliminated abstractly. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeModuleSectionRestrictionTransport {X : Scheme.{u}}
    (M : X.Modules) {U V : X.Opens} (h : U = V) (s : Γ(M, ⊤)) :
    M.presheaf.map (eqToHom h).op
        (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s) =
      M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s := by
  subst V
  simp

theorem nativeRestrictionComp_globalSection {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g]
    (M : Z.Modules) (V : X.Opens) (s : Γ(M, ⊤)) :
    ((Scheme.Modules.restrictFunctorComp f g).hom.app M).app V
        (M.presheaf.map (homOfLE (le_top : (f ≫ g) ''ᵁ V ≤ ⊤)).op s) =
      M.presheaf.map (homOfLE (le_top : g ''ᵁ (f ''ᵁ V) ≤ ⊤)).op s := by
  change M.presheaf.map (eqToHom (by simp)).op
    (M.presheaf.map (homOfLE _).op s) = _
  exact nativeModuleSectionRestrictionTransport M _ s

theorem nativeRestrictionCongr_globalSection {X Y : Scheme.{u}}
    {f g : X ⟶ Y} (h : f = g) [IsOpenImmersion f] [IsOpenImmersion g]
    (M : Y.Modules) (V : X.Opens) (s : Γ(M, ⊤)) :
    ((Scheme.Modules.restrictFunctorCongr h).hom.app M).app V
        (M.presheaf.map (homOfLE (le_top : f ''ᵁ V ≤ ⊤)).op s) =
      M.presheaf.map (homOfLE (le_top : g ''ᵁ V ≤ ⊤)).op s := by
  change M.presheaf.map (eqToHom (by simp [h])).op
    (M.presheaf.map (homOfLE _).op s) = _
  exact nativeModuleSectionRestrictionTransport M _ s

end Ladic
