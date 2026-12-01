/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.GroupTheory.GroupAction.Basic

/-! A full group element factors through the stabilizer of a point and
an inverse orbit representative. This exact identity is used to transport
the global Galois trace to a sum of continuous local decomposition actions. -/

@[expose] public noncomputable section
namespace Ladic
variable {G X : Type*} [Group G] [MulAction G X] (a : X)

def inverseOrbitPoint (g : G) : MulAction.orbit G a :=
  ⟨g⁻¹ • a, MulAction.mem_orbit a g⁻¹⟩

def inverseOrbitFactor (r : MulAction.orbit G a → G)
    (hr : ∀ i, r i • a = i.val) (g : G) : MulAction.stabilizer G a :=
  ⟨g * r (inverseOrbitPoint a g), by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [mul_smul, hr]
    exact smul_inv_smul g a⟩

theorem inverseOrbitFactor_mul_inverse (r : MulAction.orbit G a → G)
    (hr : ∀ i, r i • a = i.val) (g : G) :
    (inverseOrbitFactor a r hr g : G) * (r (inverseOrbitPoint a g))⁻¹ = g :=
  mul_inv_cancel_right _ _

end Ladic
