/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricFrameIsoTransition
import Ree.NativeRationalBaseOverlapConstants

/-! Every two-chart transition of the structural line on the original
rational base is a nonzero base constant. -/
noncomputable section
namespace Ree.InfinityChart.RationalBase
open Ladic CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]

theorem nativeRationalBaseUnitLineFrameTransition_constant
    (p : (moduleLineFrameSheaf (base (K := K)).sheaf
      (nativeGeometricLineUnit (base (K := K))).val).obj.obj (op affine.opensRange))
    (q : (moduleLineFrameSheaf (base (K := K)).sheaf
      (nativeGeometricLineUnit (base (K := K))).val).obj.obj (op infinity.opensRange)) :
    ∃ c : K, c ≠ 0 ∧
      nativeGeometricLineFrameTransition (base (K := K))
        (nativeGeometricLineUnit (base (K := K))) affine.opensRange infinity.opensRange p q =
      structuralConstantSection (base (K := K)) (schemeGlobalConstants structureMap)
        (affine.opensRange ⊓ infinity.opensRange) c := by
  let X := base (K := K)
  let M := nativeGeometricLineUnit X
  let W : X.Opens := (affine (K := K)).opensRange ⊓ (infinity (K := K)).opensRange
  let i : W ⟶ (affine (K := K)).opensRange := homOfLE inf_le_left
  let j : W ⟶ (infinity (K := K)).opensRange := homOfLE inf_le_right
  let k := schemeGlobalConstants (structureMap (K := K))
  obtain ⟨a, ha, hp⟩ := nativePolynomialChartUnitLineFrame_coefficient_is_base_constant
    K affine structureMap affine_structure p
  obtain ⟨b, hb, hq⟩ := nativePolynomialChartUnitLineFrame_coefficient_is_base_constant
    K infinity structureMap infinity_structure q
  let p' := (moduleLineFrameSheaf X.sheaf M.val).obj.map i.op p
  let q' := (moduleLineFrameSheaf X.sheaf M.val).obj.map j.op q
  have hp' : nativeUnitLineFrameCoefficient X W p' =
      structuralConstantSection X k W a :=
    (nativeUnitLineFrameCoefficient_restrict X i p).trans
      ((congrArg (X.presheaf.map i.op) hp).trans (structuralConstantSection_res X k i a))
  have hq' : nativeUnitLineFrameCoefficient X W q' =
      structuralConstantSection X k W b :=
    (nativeUnitLineFrameCoefficient_restrict X j q).trans
      ((congrArg (X.presheaf.map j.op) hq).trans (structuralConstantSection_res X k j b))
  let r := nativeGeometricLineFrameTransition X M affine.opensRange infinity.opensRange p q
  have hr : r * structuralConstantSection X k W b = structuralConstantSection X k W a := by
    have h := nativeUnitLineFrameDifference_coefficient X W q' p'
    rw [hq', hp'] at h
    exact h
  have hc : structuralConstantSection X k W (a / b) *
      structuralConstantSection X k W b = structuralConstantSection X k W a := by
    rw [← map_mul, div_mul_cancel₀ a hb]
  have hu : IsUnit (structuralConstantSection X k W b) :=
    IsUnit.map (structuralConstantSection X k W) (isUnit_iff_ne_zero.mpr hb)
  exact ⟨a / b, div_ne_zero ha hb, hu.mul_right_cancel (hr.trans hc.symm)⟩

end Ree.InfinityChart.RationalBase
