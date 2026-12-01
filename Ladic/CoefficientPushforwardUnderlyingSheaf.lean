/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleSheafPushforwardUnderlying
public import Ladic.CoefficientGlobalSections

/-! Underlying-sheaf compatibility for the original continuous
coefficient direct image on the small pro-etale sites. No derived scheme
compatibility is inferred from this ordinary comparison alone. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  {X Y : Scheme.{u}} (f : X ⟶ Y)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def largeCoefficientPushforwardUnderlyingIso :
    largeCoefficientPushforward L f ⋙
        SheafOfModules.toSheaf.{u+1} (largeCoefficientRing Y L) ≅
      SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L) ⋙
        (proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
          (ProEt.topology Y) (ProEt.topology X) :=
  moduleSheafPushforwardUnderlyingIso (coefficientBaseChange f (ULift.{u+1} L))

end Ladic
