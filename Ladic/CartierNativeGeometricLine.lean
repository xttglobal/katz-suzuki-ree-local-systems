/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CartierIdealModuleLocallyFree
public import Ladic.NativeGeometricPicard

/-! The Cartier ideal is a geometric line, with a tensor inverse from
the geometric Picard construction. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}}

theorem effectiveCartier_idealModule_localGenerators_rankOne
    (D : EffectiveCartierDivisorData X)
    (x : (effectiveCartier_idealModule_localGenerators D).I) :
    ((effectiveCartier_idealModule_localGenerators D).generators x).I = PUnit.{u+1} := rfl

def effectiveCartierNativeLine (D : EffectiveCartierDivisorData X) : NativeGeometricLine X :=
  ⟨idealSheafModule D.idealSheaf, effectiveCartier_idealModule_localGenerators D,
    inferInstance, effectiveCartier_idealModule_localGenerators_rankOne D⟩

theorem effectiveCartierNativeLine_val (D : EffectiveCartierDivisorData X) :
    (effectiveCartierNativeLine D).val = idealSheafModule D.idealSheaf := rfl

def effectiveCartierInverseLine (D : EffectiveCartierDivisorData X) : NativeGeometricLine X :=
  nativeGeometricLineInverse X (effectiveCartierNativeLine D)

def effectiveCartierInverseTensorIso (D : EffectiveCartierDivisorData X) :
    moduleTensor (R := X.sheaf.obj) (effectiveCartierInverseLine D).val
      (idealSheafModule D.idealSheaf) ≅ SheafOfModules.unit X.ringCatSheaf :=
  nativeGeometricLineInverseTensorIso X (effectiveCartierNativeLine D)

theorem effectiveCartierInverseLine_picard (D : EffectiveCartierDivisorData X) :
    nativeGeometricPicardMk X (effectiveCartierInverseLine D) =
      -nativeGeometricPicardMk X (effectiveCartierNativeLine D) := rfl

end Ladic
