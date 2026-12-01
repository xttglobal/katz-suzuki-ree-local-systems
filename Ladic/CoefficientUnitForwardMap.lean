/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientPullback

/-! The continuous coefficient forward map with its source and target
pinned to the large-coefficient module categories. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  {X Y : Scheme.{u}} (f : X ⟶ Y)

def largeCoefficientUnitForward :
    SheafOfModules.unit (largeCoefficientRing Y L) ⟶
      (largeCoefficientPushforward L f).obj
        (SheafOfModules.unit (largeCoefficientRing X L)) :=
  SheafOfModules.unitToPushforwardObjUnit
    (coefficientBaseChange f (ULift.{u+1} L))

end Ladic
