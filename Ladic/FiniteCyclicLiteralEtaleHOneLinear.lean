/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.LiteralFiniteCyclicCohomologyScalars
import Ladic.FiniteCyclicLiteralEtaleHOneNaturality
import Ladic.EllAdicCohomologyModule

/-! The affine native/literal small-etale H1 equivalence is linear for
the finite coefficient multiplication. Every additive map between ZMod
m-modules preserves that scalar action. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
def literalEtaleFiniteCyclicScalarAction (X : Scheme.{u}) (m : ℕ) :
    ZMod m →+* End ((constantSheaf (smallEtaleTopology X) Ab.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) :=
  (additiveFunctorCoefficientEnd (constantSheaf (smallEtaleTopology X) Ab.{u+1}) _).comp
    (liftedFiniteCyclicMultiplication m)

instance literalEtaleFiniteCyclicCohomologyModule (X : Scheme.{u}) (m i : ℕ) :
    Module (ZMod m) (Sheaf.H.{u+1,u+1}
      ((constantSheaf (smallEtaleTopology X) Ab.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) i) :=
  additiveFunctorScalarModule (Sheaf.functorH.{u+1,u+1} (smallEtaleTopology X) i) _
    (literalEtaleFiniteCyclicScalarAction X m)

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]

/-- Both modules use their own coefficient endomorphisms. -/
def finiteCyclicLiteralEtaleHOneLinearEquiv (r : ℕ) :
    Sheaf.H.{u+1,u+1}
      ((ellAdicFiniteConstantSystem (Spec (.of R)) p).obj (.op r)) 1 ≃ₗ[ZMod (p^r)]
    Sheaf.H.{u+1,u+1}
      ((constantSheaf (smallEtaleTopology (Spec (.of R))) Ab.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} (ZMod (p^r))))) 1 := by
  letI : Module (ZMod (p^r))
      (Sheaf.H.{u+1,u+1}
        ((constantSheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}).obj
          (AddCommGrpCat.of (ULift.{u+1} (ZMod (p^r))))) 1) :=
    ellAdicFiniteCohomologyModule (Spec (.of R)) p r 1
  exact { finiteCyclicLiteralEtaleHOneAddEquiv R (p^r) with
    map_smul' := ZMod.map_smul (finiteCyclicLiteralEtaleHOneAddEquiv R (p^r)) }

theorem finiteCyclicLiteralEtaleHOneLinearEquiv_toAddEquiv (r : ℕ) :
    (finiteCyclicLiteralEtaleHOneLinearEquiv R p r).toAddEquiv =
      finiteCyclicLiteralEtaleHOneAddEquiv R (p^r) := rfl

end Ladic
