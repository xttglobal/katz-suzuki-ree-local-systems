/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Ring.Hom.Defs

/-! Scalar Artin--Schreier equations under a ring homomorphism. The proof
is generic, so the chart modules that use it need not normalize their
dependent field and completed-ring constructions during rewriting. -/
namespace Ladic
set_option autoImplicit false

theorem ringHom_cubicASRoot_equation {K R : Type*} [Ring K] [Ring R]
    (phi : K →+* R) (z A B : K) (h : z ^ 3 - z = A - B) :
    phi z ^ 3 - phi z = phi A - phi B := by
  simpa only [phi.map_sub, phi.map_pow] using congrArg phi h

end Ladic
