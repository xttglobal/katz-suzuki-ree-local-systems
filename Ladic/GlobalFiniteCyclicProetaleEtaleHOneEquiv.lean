/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.GlobalConstantAbelianEtaleHOneEquiv
import Ladic.ConstantAbelianUnderlyingSets
import Mathlib.Data.ZMod.Basic

/-! Original finite-cyclic coefficients: the constant underlying group
hypothesis is discharged, for every scheme. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def globalFiniteCyclicProetaleEtaleHOneAddEquiv (X : Scheme.{u}) (m : ℕ) :=
  globalConstantAbelianProetaleEtaleHOneAddEquiv X
    (constantAbelianSheaf_underlying_isConstant X
      (AddCommGrpCat.of (ULift.{u+1} (ZMod m))))

theorem globalFiniteCyclicProetaleEtaleHOneAddEquiv_apply (X : Scheme.{u}) (m : ℕ)
    (x : Sheaf.H.{u+1,u+1}
      ((constantSheaf (ProEt.topology X) Ab.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) 1) :
    globalFiniteCyclicProetaleEtaleHOneAddEquiv X m x =
      globalConstantAbelianEtaleHOneRestriction X
        (constantAbelianSheaf_underlying_isConstant X
          (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) x := rfl

end Ladic
