/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeGlobalSectionUnitMap
public import Ladic.NativeUnitStalkCoordinate
public import Ladic.NativeStalkScalarActionUniqueness

/-! The stalk map of the morphism induced by a section is scalar
multiplication by that section's germ. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} (M : X.Modules) (s : Γ(M, ⊤))

theorem nativeGlobalSectionUnitMap_stalk_apply (x : X) (r : X.presheaf.stalk x) :
    (TopCat.Presheaf.stalkFunctor Ab x).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map
        (nativeGlobalSectionUnitMap M s)).hom
      ((nativeUnitStalkCoordinate X x).inv r) =
    r • M.presheaf.germ ⊤ x trivial s := by
  obtain ⟨U, hx, r, rfl⟩ := X.presheaf.exists_germ_eq r
  have hunit := congrArg ((nativeUnitStalkCoordinate X x).inv)
    (nativeUnitStalkCoordinate_germ X x U hx r)
  simp only [Iso.hom_inv_id_apply] at hunit
  rw [← hunit]
  have hg := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    ((SheafOfModules.toSheaf X.ringCatSheaf).map
      (nativeGlobalSectionUnitMap M s)).hom r
  refine hg.trans ?_
  change M.presheaf.germ U x hx
    (Scheme.Modules.Hom.app (nativeGlobalSectionUnitMap M s) U r) = _
  rw [nativeGlobalSectionUnitMap_apply, ← nativeSchemeStalkSMul_germ]
  change X.presheaf.germ U x hx r •
      M.presheaf.germ U x hx (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) = _
  rw [M.presheaf.germ_res_apply]

end Ladic
