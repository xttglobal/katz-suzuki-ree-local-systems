/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.FiniteCyclicLiteralEtaleHOneLinear
import Ladic.LiteralFiniteCyclicCohomologyScalars
import Ladic.GlobalFiniteCyclicLiteralEtaleHOneNaturality
import Ladic.EllAdicCohomologyModule

/-! The global native/literal small-etale H1 equivalence is linear for
the finite coefficient multiplication. Every additive map between ZMod
m-modules preserves that scalar action. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]

/-- Both modules use their own coefficient endomorphisms. -/
def globalFiniteCyclicLiteralEtaleHOneLinearEquiv (r : ℕ) :
    Sheaf.H.{u+1,u+1}
      ((ellAdicFiniteConstantSystem X p).obj (.op r)) 1 ≃ₗ[ZMod (p^r)]
    Sheaf.H.{u+1,u+1}
      ((constantSheaf (smallEtaleTopology X) Ab.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} (ZMod (p^r))))) 1 := by
  letI : Module (ZMod (p^r))
      (Sheaf.H.{u+1,u+1}
        ((constantSheaf (ProEt.topology X) Ab.{u+1}).obj
          (AddCommGrpCat.of (ULift.{u+1} (ZMod (p^r))))) 1) :=
    ellAdicFiniteCohomologyModule X p r 1
  exact { globalFiniteCyclicLiteralEtaleHOneAddEquiv X (p^r) with
    map_smul' := ZMod.map_smul (globalFiniteCyclicLiteralEtaleHOneAddEquiv X (p^r)) }

theorem globalFiniteCyclicLiteralEtaleHOneLinearEquiv_toAddEquiv (r : ℕ) :
    (globalFiniteCyclicLiteralEtaleHOneLinearEquiv X p r).toAddEquiv =
      globalFiniteCyclicLiteralEtaleHOneAddEquiv X (p^r) := rfl

end Ladic
