/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeProetaleOpenRestrictionInverseImage
import Ladic.NativeProetaleOpenCohomologyDerivedEvaluation

/-! Open inverse image preserves injectives, via exact extension by zero
and the checked restriction adjunction comparison. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
instance nativeOpenAbInverseImage_preservesInjectiveObjects :
    (proetaleAbInverseImage j).PreservesInjectiveObjects where
  injective_obj {F} hF := by
    letI := hF
    have hR : Injective ((proetaleOpenRestriction j).obj F) := inferInstance
    exact Injective.of_iso
      ((nativeProetaleOpenRestrictionInverseImageIso j).app F).symm hR
end Ladic
