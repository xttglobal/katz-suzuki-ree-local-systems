/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Module stalks transport through an open restriction isomorphism; the
transport formula is compatible with germs. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry TopCat
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
  (M : Y.Modules) (N : X.Modules)
  (e : (Scheme.Modules.restrictFunctor f).obj M ≅ N)

def nativeOpenModuleStalkIso (x : X) : M.presheaf.stalk (f x) ≅ N.presheaf.stalk x :=
  ((Scheme.Modules.restrictStalkNatIso f x).app M).symm ≪≫
    (TopCat.Presheaf.stalkFunctor Ab x).mapIso ((Scheme.Modules.toPresheaf X).mapIso e)

theorem nativeOpenModuleStalkIso_germ (x : X) (U : X.Opens) (hx : x ∈ U)
    (ω : Γ(M, f ''ᵁ U)) :
    (nativeOpenModuleStalkIso f M N e x).hom
      (M.presheaf.germ (f ''ᵁ U) (f x) (by simpa) ω) =
        N.presheaf.germ U x hx (e.hom.app U ω) := by
  change (TopCat.Presheaf.stalkFunctor Ab x).map e.hom.mapPresheaf
    ((Scheme.Modules.restrictStalkNatIso f x).inv.app M
      (M.presheaf.germ (f ''ᵁ U) (f x) (by simpa) ω)) = _
  have hg := ConcreteCategory.congr_hom
    (Scheme.Modules.germ_restrictStalkNatIso_inv_app f x M hx) ω
  rw [show (Scheme.Modules.restrictStalkNatIso f x).inv.app M
      (M.presheaf.germ (f ''ᵁ U) (f x) (by simpa) ω) =
      ((Scheme.Modules.restrictFunctor f).obj M).presheaf.germ U x hx ω from hg]
  exact TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx e.hom.mapPresheaf ω

end Ladic
