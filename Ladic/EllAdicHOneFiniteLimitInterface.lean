/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicFiniteTowerInterface
import Ladic.ExtOneTowerComparison
import Ladic.EllAdicProductDifference
import Ladic.ProetaleExactProductsGlobal
import Ladic.EllAdicFiniteTowerCompatibility
import Ladic.EllAdicFiniteReductionCompatibility

/-! H¹/limit comparison directly from the verified Ext exact sequence,
coefficient product-difference sequence, and exact pro-etale products. The
proof does not import primitive roots or Kummer theory. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private def ellAdicHOneNativeLimitEquiv (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] :
    X.EllAdicCohomology p 1 ≃+
      compatibleSequenceSubgroup
        (fun r => Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem X p).obj (op r)) 1)
        (fun r => Sheaf.H.map.{u+1,u+1}
          ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ r)).op) 1) := by
  letI := proetaleAb_hasExactProducts X ℕ
  exact extOneTowerEquiv
    ((constantSheaf (ProEt.topology X) Ab.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} ℤ)))
    (ellAdicFiniteConstantSystem X p) (ellAdicConstantCone X p)
    (ellAdicProductDifference_shortExact X p)
    (ellAdicProductDifference_hom_surjective X p)

def ellAdicHOneFiniteLimitEquiv (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] :
    X.EllAdicCohomology p 1 ≃+ ellAdicFiniteHOneLimit X p :=
  (ellAdicHOneNativeLimitEquiv X p).trans
    (compatibleSequenceEquiv _ _ (fun _ => AddEquiv.refl _) (by
      intro r x
      exact (congrArg (fun f => f x) (ellAdicFiniteHOneTransition_eq X p r)).symm))

private theorem ellAdicHOneFiniteLimitEquiv_coordinate_proof
    (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (x : X.EllAdicCohomology p 1) (r : ℕ) :
    (ellAdicHOneFiniteLimitEquiv X p x).val r = ellAdicHOneReduction X p r x :=
  (show (ellAdicHOneFiniteLimitEquiv X p x).val r =
      Sheaf.H.map.{u+1,u+1} ((ellAdicConstantCone X p).π.app (op r)) 1 x from rfl).trans
    (congrArg (fun f => f x) (ellAdicHOneReduction_eq X p r)).symm

theorem ellAdicHOneFiniteLimitEquiv_coordinate
    (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (x : X.EllAdicCohomology p 1) (r : ℕ) :
    (ellAdicHOneFiniteLimitEquiv X p x).val r = ellAdicHOneReduction X p r x :=
  ellAdicHOneFiniteLimitEquiv_coordinate_proof X p x r

end Ladic
