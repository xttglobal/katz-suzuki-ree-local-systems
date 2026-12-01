/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CompatibleCyclicKummerPrimitiveValue
import Ladic.PrimitiveRootKummerCohomology

/-! The compatible cyclic Kummer map, with its chosen roots, commutes
with geometric pullback over the constant field. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type u} [Field K] [IsSepClosed K] {X Y : Scheme.{u}}

theorem compatibleCyclicKummerHOneMap_pullback
    (f : X ⟶ Y) (bX : X ⟶ Spec (.of K)) (bY : Y ⟶ Spec (.of K))
    (hf : f ≫ bY = bX) (p : ℕ) [Fact p.Prime]
    (hunit : IsUnit (p : K)) (r : ℕ)
    (x : Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem Y p).obj (Opposite.op r)) 1) :
    compatibleCyclicKummerHOneMap bX p (Fact.out : p.Prime).pos hunit r
      (ellAdicFiniteCohomologyPullback f p r 1 x) =
    proetaleGmCohomologyPullback f 1
      (compatibleCyclicKummerHOneMap bY p (Fact.out : p.Prime).pos hunit r x) :=
  (compatibleCyclicKummerHOneMap_primitive_value bX p
    (Fact.out : p.Prime).pos hunit r _).trans
      ((primitiveRootKummerInclusionCohomology_naturality f bX bY hf p hunit r 1 x).trans
        (congrArg (proetaleGmCohomologyPullback f 1)
          (compatibleCyclicKummerHOneMap_primitive_value bY p
            (Fact.out : p.Prime).pos hunit r x)).symm)

end Ladic
