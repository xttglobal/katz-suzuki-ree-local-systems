/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! A restricted unit frame evaluates the same global section through
the structure map on global sections. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeModuleHom_globalRestriction {X : Scheme.{u}}
    {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) (s : Γ(M, ⊤)) :
    φ.app U (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) =
      N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (φ.app ⊤ s) :=
  ConcreteCategory.congr_hom
    (φ.mapPresheaf.naturality (homOfLE (le_top : U ≤ ⊤)).op) s

theorem nativeOpenUnitFrame_globalRestriction {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] (r : Γ(Y, ⊤)) :
    (f.appIso ⊤).hom
        (Y.presheaf.map (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op r) =
      f.appTop r := by
  have h : Y.presheaf.map (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op ≫
      (f.appIso ⊤).hom = f.appTop := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    simp [Scheme.Hom.appLE]
  exact ConcreteCategory.congr_hom h r

theorem nativeRestrictedUnitFrame_globalRestriction {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules)
    (e : M ≅ SheafOfModules.unit Y.ringCatSheaf) (s : Γ(M, ⊤)) :
    ((Scheme.Modules.restrictFunctor f).mapIso e ≪≫
        Scheme.Modules.restrictUnitIso f).hom.app ⊤
      (M.presheaf.map (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op s) =
        f.appTop (e.hom.app ⊤ s) := by
  change (f.appIso ⊤).hom
    (e.hom.app (f ''ᵁ ⊤)
      (M.presheaf.map (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op s)) = _
  exact (congrArg (fun z => (f.appIso ⊤).hom z)
    (nativeModuleHom_globalRestriction e.hom (f ''ᵁ ⊤) s)).trans
      (nativeOpenUnitFrame_globalRestriction f (e.hom.app ⊤ s))

end Ladic
