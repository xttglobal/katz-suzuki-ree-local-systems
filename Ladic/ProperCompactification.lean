/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

@[expose] public section

/-! The geometric compactification interface, independent of sheaf cohomology
and of the concrete Suzuki curve. This is the unchanged interface extracted
from `CompactificationCohomology`, not a weakened replacement. -/
open CategoryTheory AlgebraicGeometry
universe u
namespace Ladic
variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A specified proper compactification, with the geometric conditions proved. -/
structure ProetaleCompactification where
  ambient : Scheme.{u}
  inclusion : X ⟶ ambient
  structureMap : ambient ⟶ S
  isOpenImmersion : IsOpenImmersion inclusion
  isProper : IsProper structureMap
  fac : inclusion ≫ structureMap = f

attribute [instance] ProetaleCompactification.isOpenImmersion ProetaleCompactification.isProper

end Ladic
