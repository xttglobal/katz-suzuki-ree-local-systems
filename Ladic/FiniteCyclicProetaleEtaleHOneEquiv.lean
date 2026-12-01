/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ConstantAbelianEtaleHOneEquiv
import Ladic.ConstantAbelianUnderlyingSets
import Mathlib.Data.ZMod.Basic

/-! Original finite-cyclic coefficients: the constant underlying group
hypothesis is discharged, for every affine scheme. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def finiteCyclicProetaleEtaleHOneAddEquiv (R : Type u) [CommRing R] (m : ℕ) :=
  constantAbelianProetaleEtaleHOneAddEquiv R
    (constantAbelianSheaf_underlying_isConstant (Spec (.of R))
      (AddCommGrpCat.of (ULift.{u+1} (ZMod m))))

theorem finiteCyclicProetaleEtaleHOneAddEquiv_apply (R : Type u) [CommRing R] (m : ℕ)
    (x : Sheaf.H.{u+1,u+1}
      ((constantSheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) 1) :
    finiteCyclicProetaleEtaleHOneAddEquiv R m x =
      constantAbelianEtaleHOneRestriction R
        (constantAbelianSheaf_underlying_isConstant (Spec (.of R))
          (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) x := rfl

end Ladic
