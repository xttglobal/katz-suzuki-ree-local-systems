/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Restriction frames are recovered from already constructed pullback
frames while the module objects remain abstract. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry

def nativeRestrictionFrameFromPullback {X Y : Scheme.{u}} (i : Y ⟶ X)
    [IsOpenImmersion i] (M : X.Modules) (P : Y.Modules)
    (e : (Scheme.Modules.pullback i).obj M ≅ P) : M.restrict i ≅ P :=
  (Scheme.Modules.restrictFunctorIsoPullback i).app M ≪≫ e

theorem nativeRestrictionFrameFromPullback_cancel {X Y : Scheme.{u}} (i : Y ⟶ X)
    [IsOpenImmersion i] (M : X.Modules) (P : Y.Modules) (e : M.restrict i ≅ P) :
    nativeRestrictionFrameFromPullback i M P
      (((Scheme.Modules.restrictFunctorIsoPullback i).app M).symm ≪≫ e) = e := by
  apply Iso.ext
  simp only [nativeRestrictionFrameFromPullback, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end Ladic
