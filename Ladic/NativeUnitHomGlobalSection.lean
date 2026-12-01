/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeGlobalSectionStalkAction

/-! Every morphism from the structure module is induced by its value at
one on the whole open. This allows a local source line frame to reuse
the intrinsic same-section ideal comparison. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} (M : X.Modules)
  (φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)

def nativeUnitHomGlobalSection : Γ(M, ⊤) := φ.val.app (op ⊤) (1 : Γ(X, ⊤))

theorem nativeUnitHom_eq_globalSectionUnitMap :
    φ = nativeGlobalSectionUnitMap M (nativeUnitHomGlobalSection M φ) := by
  apply M.unitHomEquiv.injective
  change M.unitHomEquiv φ =
    M.unitHomEquiv (M.unitHomEquiv.symm (nativeGlobalSectionFamily M _))
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  funext U
  change φ.val.app U (1 : Γ(X, U.unop)) =
    M.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op
      (φ.val.app (op ⊤) (1 : Γ(X, ⊤)))
  have h := ConcreteCategory.congr_hom
    (φ.val.naturality (homOfLE (le_top : U.unop ≤ ⊤)).op) (1 : Γ(X, ⊤))
  change φ.val.app U (X.presheaf.map (homOfLE le_top).op (1 : Γ(X, ⊤))) = _ at h
  rw [map_one] at h
  exact h

end Ladic
