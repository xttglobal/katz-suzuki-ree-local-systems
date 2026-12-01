/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicFiniteTowerInterface
public import Ladic.EllAdicFiniteConstantSystem
import Ladic.EllAdicFiniteConstantSystemStep
import all Ladic.EllAdicFiniteTowerInterface

/-! Coefficient reduction compatibility, established before importing Ext exactness. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

private theorem ellAdicFiniteHOneTransition_eq_proof (X : Scheme.{u})
    (p : ℕ) [Fact p.Prime] (r : ℕ) :
    ellAdicFiniteHOneTransition X p r =
      Sheaf.H.map.{u+1,u+1}
        ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ r)).op) 1 := by
  change constantCyclicHOneReduction X p r = _
  rw [ellAdicFiniteConstantSystem_step]
  rfl

theorem ellAdicFiniteHOneTransition_eq (X : Scheme.{u})
    (p : ℕ) [Fact p.Prime] (r : ℕ) :
    ellAdicFiniteHOneTransition X p r =
      Sheaf.H.map.{u+1,u+1}
        ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ r)).op) 1 :=
  ellAdicFiniteHOneTransition_eq_proof X p r

end Ladic
