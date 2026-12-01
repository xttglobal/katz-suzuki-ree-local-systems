/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExtOneTowerComparison
public import Ladic.EllAdicProductDifference
public import Ladic.ProetaleExactProductsGlobal
public import Ladic.EllAdicFiniteConstantSystemStep
public import Ladic.CompatibleCyclicKummerTower

/-! Mathlib ell-adic H¹ is the compatible inverse limit of finite
constant-coefficient H¹. Both exact products and the degree-zero lifting
condition are proved for the pro-etale site. -/

@[expose] public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]

def ellAdicHOneLimitEquiv :
    X.EllAdicCohomology p 1 ≃+
      compatibleSequenceSubgroup
        (fun n => Sheaf.H.{u + 1, u + 1}
          ((ellAdicFiniteConstantSystem X p).obj (op n)) 1)
        (fun n => Sheaf.H.map.{u + 1, u + 1}
          ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ n)).op) 1) := by
  letI := proetaleAb_hasExactProducts X ℕ
  exact extOneTowerEquiv
    ((constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)))
    (ellAdicFiniteConstantSystem X p) (ellAdicConstantCone X p)
    (ellAdicProductDifference_shortExact X p)
    (ellAdicProductDifference_hom_surjective X p)

theorem ellAdicHOneLimitEquiv_coordinate (x : X.EllAdicCohomology p 1) (n : ℕ) :
    (ellAdicHOneLimitEquiv X p x).val n =
      Sheaf.H.map.{u + 1, u + 1} ((ellAdicConstantCone X p).π.app (op n)) 1 x := rfl

/-- The same equivalence in the finite cyclic coefficients and
reductions used by the verified compatible Kummer tower. -/
def ellAdicHOneConstantCyclicLimitEquiv :
    X.EllAdicCohomology p 1 ≃+
      compatibleSequenceSubgroup
        (fun n => Sheaf.H.{u + 1, u + 1}
          ((constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
            (AddCommGrpCat.of (ULift.{u + 1} (ZMod (p ^ n))))) 1)
        (constantCyclicHOneReduction X p) :=
  (ellAdicHOneLimitEquiv X p).trans
    (compatibleSequenceEquiv _ _ (fun _ => AddEquiv.refl _) (by
      intro n x
      change Sheaf.H.map.{u + 1, u + 1}
          ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ n)).op) 1 x = _
      rw [ellAdicFiniteConstantSystem_step]
      rfl))

theorem ellAdicHOneConstantCyclicLimitEquiv_coordinate
    (x : X.EllAdicCohomology p 1) (n : ℕ) :
    (ellAdicHOneConstantCyclicLimitEquiv X p x).val n =
      Sheaf.H.map.{u + 1, u + 1} ((ellAdicConstantCone X p).π.app (op n)) 1 x := rfl

end Ladic
