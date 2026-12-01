/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientUnitCompositeForwardIso

/-! A commutative cover/reflection square is stored at Scheme level. Unit
maps and their covariance are checked with the Scheme objects opaque,
independently of any ring-chart construction. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
structure NativeUnitCoverReflectionSquare where
  X : Scheme.{u}
  Y : Scheme.{u}
  Z : Scheme.{u}
  e : X ≅ Y
  q : Y ⟶ Z
  r : X ⟶ Z
  triangle : e.hom ≫ q = r
  a : Y ⟶ Y
  b : X ⟶ X
  fixedSource : a ≫ q = q
  fixedTarget : b ≫ r = r
  commutativity : e.hom ≫ a = b ≫ e.hom

variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  (D : NativeUnitCoverReflectionSquare.{u})
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def nativeUnitCoverReflectionIso :=
  coefficientUnitCompositeForwardIso L D.e D.q D.r D.triangle

def nativeUnitCoverSourceMap :=
  coefficientUnitCompositeForward L D.a D.q D.q D.fixedSource

def nativeUnitCoverTargetMap :=
  coefficientUnitCompositeForward L D.b D.r D.r D.fixedTarget

theorem nativeUnitCoverReflection_comm :
    nativeUnitCoverSourceMap L D ≫ (nativeUnitCoverReflectionIso L D).hom =
      (nativeUnitCoverReflectionIso L D).hom ≫ nativeUnitCoverTargetMap L D :=
  coefficientUnitCompositeForward_square L D.e.hom D.q D.r D.triangle
    D.a D.b D.fixedSource D.fixedTarget D.commutativity

end Ladic
