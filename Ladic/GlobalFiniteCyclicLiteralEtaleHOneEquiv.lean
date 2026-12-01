/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.GlobalFiniteCyclicProetaleEtaleHOneEquiv
import Ladic.GlobalEtaleAbelianConstantRestriction

/-! Small-etale finite cyclic coefficients at the target of the global
H1 torsor comparison. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def globalFiniteCyclicLiteralEtaleHOneAddEquiv (X : Scheme.{u}) (m : ℕ) :
    Sheaf.H.{u+1,u+1}
      ((constantSheaf (ProEt.topology X) Ab.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) 1 ≃+
      Sheaf.H.{u+1,u+1}
        ((constantSheaf (smallEtaleTopology X) Ab.{u+1}).obj
          (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) 1 :=
  (globalFiniteCyclicProetaleEtaleHOneAddEquiv X m).trans
    (((Sheaf.functorH.{u+1,u+1} (smallEtaleTopology X) 1).mapIso
      ((globalEtaleAbelianRestrictionConstantIso X).app
        (AddCommGrpCat.of (ULift.{u+1} (ZMod m))))).addCommGroupIsoToAddEquiv)

theorem globalFiniteCyclicLiteralEtaleHOneAddEquiv_apply (X : Scheme.{u}) (m : ℕ)
    (x : Sheaf.H.{u+1,u+1}
      ((constantSheaf (ProEt.topology X) Ab.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) 1) :
    globalFiniteCyclicLiteralEtaleHOneAddEquiv X m x =
      Sheaf.H.map ((globalEtaleAbelianRestrictionConstantIso X).hom.app
        (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) 1
        (globalConstantAbelianEtaleHOneRestriction X
          (constantAbelianSheaf_underlying_isConstant X
            (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) x) := rfl

end Ladic
