/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
public import Mathlib.Data.ZMod.Basic
import Ladic.EllAdicConstantLimit

/-! Constant-coefficient H¹ and reduction of Mathlib ell-adic H¹, exposing
no completion or cohomology/inverse-limit proof forest. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

/-- Sheaf cohomology with constant cyclic coefficients. -/
abbrev ellAdicFiniteHOne (X : Scheme.{u}) (p r : ℕ) :=
  Sheaf.H.{u+1,u+1}
    ((constantSheaf (ProEt.topology X) Ab.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod (p ^ r))))) 1

/-- H¹ of the coefficient projection from the ell-adic sheaf. -/
def ellAdicHOneReduction (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (r : ℕ) :
    X.EllAdicCohomology p 1 →+ ellAdicFiniteHOne X p r :=
  Sheaf.H.map.{u+1,u+1} ((ellAdicConstantCone X p).π.app (.op r)) 1

end Ladic
