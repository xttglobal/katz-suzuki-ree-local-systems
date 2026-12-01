/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.FiniteCyclicProetaleEtaleHOneEquiv
import Ladic.EtaleAbelianConstantRestriction

/-! Small-etale finite cyclic coefficients at the target of the affine
H1 torsor comparison. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def finiteCyclicLiteralEtaleHOneAddEquiv (R : Type u) [CommRing R] (m : ℕ) :
    Sheaf.H.{u+1,u+1}
      ((constantSheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) 1 ≃+
      Sheaf.H.{u+1,u+1}
        ((constantSheaf (smallEtaleTopology (Spec (.of R))) Ab.{u+1}).obj
          (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) 1 :=
  (finiteCyclicProetaleEtaleHOneAddEquiv R m).trans
    (((Sheaf.functorH.{u+1,u+1} (smallEtaleTopology (Spec (.of R))) 1).mapIso
      ((etaleAbelianRestrictionConstantIso R).app
        (AddCommGrpCat.of (ULift.{u+1} (ZMod m))))).addCommGroupIsoToAddEquiv)

theorem finiteCyclicLiteralEtaleHOneAddEquiv_apply (R : Type u) [CommRing R] (m : ℕ)
    (x : Sheaf.H.{u+1,u+1}
      ((constantSheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) 1) :
    finiteCyclicLiteralEtaleHOneAddEquiv R m x =
      Sheaf.H.map ((etaleAbelianRestrictionConstantIso R).hom.app
        (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) 1
        (constantAbelianEtaleHOneRestriction R
          (constantAbelianSheaf_underlying_isConstant (Spec (.of R))
            (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) x) := rfl

end Ladic
