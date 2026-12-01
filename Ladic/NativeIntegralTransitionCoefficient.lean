/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.FunctionField

/-! A rational frame equality determines the regular overlap coefficient
on an integral scheme. The restrictions and their original section-ring
actions are retained, so the equality can be used directly for
module-section gluing. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme} [IsIntegral X]

theorem nativeIntegralRestriction_germToFunctionField
    {U V : X.Opens} [Nonempty U] [Nonempty V] (i : V ⟶ U) (a : Γ(X, U)) :
    X.germToFunctionField V (X.presheaf.map i.op a) = X.germToFunctionField U a := by
  exact X.presheaf.germ_res_apply i (genericPoint X) _ a

theorem nativeIntegralTransition_regularCoefficient
    (U V W : X.Opens) [Nonempty U] [Nonempty V] [Nonempty W]
    (i : W ⟶ U) (j : W ⟶ V)
    (g : Γ(X, U)) (v : Γ(X, V)) (c : Γ(X, W)) (k : ℕ)
    (h : X.germToFunctionField W c =
      X.germToFunctionField V v * (X.germToFunctionField U g) ^ (k : ℤ)) :
    c = X.presheaf.map j.op v * (X.presheaf.map i.op g) ^ k := by
  apply X.germToFunctionField_injective W
  exact h.trans (by
    rw [map_mul, map_pow, nativeIntegralRestriction_germToFunctionField,
      nativeIntegralRestriction_germToFunctionField, zpow_natCast])

end Ladic
