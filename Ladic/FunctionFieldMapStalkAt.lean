/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SchemeStalkFunctionField

/-! Pullback from a named target-point stalk commutes with the
function-field map, retaining the point-image equality. -/
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
set_option autoImplicit false

theorem functionFieldMap_stalkAt {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (hf : f (genericPoint X) = genericPoint Y)
    (x : X) (y : Y) (hx : f x = y) :
    (functionFieldMap f hf).comp (algebraMap (Y.presheaf.stalk y) Y.functionField) =
      (algebraMap (X.presheaf.stalk x) X.functionField).comp (stalkMapAt f x y hx).hom :=
  congrArg CommRingCat.Hom.hom
    (stalkMapAt_specializes f (genericPoint X) x (genericPoint Y) y hf hx
      (genericPoint_specializes x) (genericPoint_specializes y))

end Ladic
