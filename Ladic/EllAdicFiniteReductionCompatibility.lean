/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicFiniteReductionInterface
public import Ladic.EllAdicConstantLimit
import all Ladic.EllAdicFiniteReductionInterface

public section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

private theorem ellAdicHOneReduction_eq_proof (X : Scheme.{u})
    (p : ℕ) [Fact p.Prime] (r : ℕ) :
    ellAdicHOneReduction X p r =
      Sheaf.H.map.{u+1,u+1} ((ellAdicConstantCone X p).π.app (.op r)) 1 := rfl

theorem ellAdicHOneReduction_eq (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (r : ℕ) :
    ellAdicHOneReduction X p r =
      Sheaf.H.map.{u+1,u+1} ((ellAdicConstantCone X p).π.app (.op r)) 1 :=
  ellAdicHOneReduction_eq_proof X p r

end Ladic
