/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeStalkDifferentialLength
public import Ladic.SchemeGenericStalkMap

/-! Differential length for the original stalk map with its image point
specified by an equality, retaining the ring-map algebra. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u

theorem schemeStalkDifferentialLength_eq_stalkMapAt {X Y : Scheme.{u}}
    (f : X ⟶ Y) (x : X) (y : Y) (h : f x = y) :
    schemeStalkDifferentialLength f x =
      Module.length (X.presheaf.stalk x) (CommRingCat.KaehlerDifferential (stalkMapAt f x y h)) := by
  subst y
  rfl

end Ladic
