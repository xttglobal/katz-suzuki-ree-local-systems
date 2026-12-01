/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeTensorInverseFrameTransition

/-! The same local Cartier equation normalizes the inverse transition
with the opposite exponent and the inverse unit section. This avoids
comparing exponents of separately chosen frames. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
variable {X : Scheme.{u}} [IsIntegral X] (M N : X.Modules)

theorem nativeTensorInverseFrameTransition_normalization
    (P : moduleTensor (R := X.sheaf.obj) N M ≅ SheafOfModules.unit X.ringCatSheaf)
    {A B W G V : X.Opens} [Nonempty W] [Nonempty G] [Nonempty V]
    (i : W ⟶ A) (j : W ⟶ B)
    (eA : M.over A ≅ SheafOfModules.unit (X.ringCatSheaf.over A))
    (eB : M.over B ≅ SheafOfModules.unit (X.ringCatSheaf.over B))
    (g : Γ(X, G)) (v : Γ(X, V)) (hv : IsUnit v) (k : ℤ)
    (hn : X.germToFunctionField W
      (nativeOverUnitEndomorphismCoefficient W
        ((localLineRefinementIso M i eA).inv ≫ (localLineRefinementIso M j eB).hom)) =
      X.germToFunctionField V v * (X.germToFunctionField G g) ^ k) :
    X.germToFunctionField W
      (nativeOverUnitEndomorphismCoefficient W
        ((localLineRefinementIso N i (nativeTensorInverseFrame M N A P eA)).inv ≫
          (localLineRefinementIso N j (nativeTensorInverseFrame M N B P eB)).hom)) =
      X.germToFunctionField V ((hv.unit⁻¹ : Γ(X, V)ˣ) : Γ(X, V)) *
        (X.germToFunctionField G g) ^ (-k) := by
  rw [nativeTensorInverseFrameTransition_rational M N P i j eA eB, hn,
    mul_inv_rev, map_units_inv, hv.unit_spec, zpow_neg]
  exact mul_comm _ _

end Ladic
