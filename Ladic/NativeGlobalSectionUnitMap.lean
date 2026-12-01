/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! A global module section induces its morphism from the structure
module, with its restriction and scalar formula. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} (M : X.Modules) (s : Γ(M, ⊤))

def nativeGlobalSectionFamily : M.sections :=
  PresheafOfModules.sectionsMk (M := M.val)
    (fun U => M.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op s)
    (by
      intro U V f
      change M.presheaf.map f
        (M.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op s) =
          M.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op s
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl)

def nativeGlobalSectionUnitMap : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M :=
  M.unitHomEquiv.symm (nativeGlobalSectionFamily M s)

theorem nativeGlobalSectionUnitMap_one (U : X.Opens) :
    Scheme.Modules.Hom.app (nativeGlobalSectionUnitMap M s) U (1 : Γ(X, U)) =
      M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s := by
  have h := congrArg (fun t : M.sections => t.val (.op U))
    (M.unitHomEquiv.apply_symm_apply (nativeGlobalSectionFamily M s))
  exact h

theorem nativeGlobalSectionUnitMap_apply (U : X.Opens) (r : Γ(X, U)) :
    Scheme.Modules.Hom.app (nativeGlobalSectionUnitMap M s) U r =
      r • M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s := by
  have h := Scheme.Modules.Hom.app_smul (nativeGlobalSectionUnitMap M s)
    r (1 : Γ(X, U))
  have hr : (r • (1 : Γ(X, U))) = r := by simp only [smul_eq_mul, mul_one]
  rw [hr, nativeGlobalSectionUnitMap_one] at h
  exact h

end Ladic
