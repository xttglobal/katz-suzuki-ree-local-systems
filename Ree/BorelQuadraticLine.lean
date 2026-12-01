/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BorelGroup
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

@[expose] public noncomputable section

namespace Ree

open scoped Classical

variable (n : ℕ) {E : Type} [Field E] [Fintype (ReeField n)]

/-- The quadratic character of the Borel tame projection. -/
def borelQuadraticLine : Representation E (BorelGroup n) E :=
  { toFun g := LinearMap.mulLeft E
      (quadraticChar (ReeField n) (g.right : ReeField n) : E)
    map_one' := by ext; simp
    map_mul' g h := by
      apply LinearMap.ext
      intro x
      simp [map_mul] }

@[simp] theorem borelQuadraticLine_apply (g : BorelGroup n) (x : E) :
    borelQuadraticLine (E := E) n g x =
      (quadraticChar (ReeField n) (g.right : ReeField n) : E) * x := rfl

end Ree
