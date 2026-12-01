/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CechUnitCoaction

@[expose] public noncomputable section
open TensorProduct
namespace Ladic
variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- Reverse every transition of a normalized unit cocycle. This records the
choice between a line and its dual explicitly. -/
def CechUnitCocycle.inverse (g : CechUnitCocycle R S) : CechUnitCocycle R S where
  unit := g.unit⁻¹
  diagonal := by
    have h : Units.map (Algebra.TensorProduct.lmul' R).toMonoidHom g.unit = 1 :=
      Units.ext g.diagonal
    have h' : Units.map (Algebra.TensorProduct.lmul' R).toMonoidHom g.unit⁻¹ = 1 := by
      rw [map_inv, h, inv_one]
    exact congrArg (fun a : Sˣ => a.val) h'
  cocycle := by
    have h : Units.map (cechUnit13 R S).toMonoidHom g.unit =
        Units.map (cechUnit12 R S).toMonoidHom g.unit *
          Units.map (cechUnit23 R S).toMonoidHom g.unit := Units.ext g.cocycle
    have h' : Units.map (cechUnit13 R S).toMonoidHom g.unit⁻¹ =
        Units.map (cechUnit12 R S).toMonoidHom g.unit⁻¹ *
          Units.map (cechUnit23 R S).toMonoidHom g.unit⁻¹ := by
      simp only [map_inv]
      rw [h, mul_inv_rev]
      exact mul_comm
        ((Units.map (cechUnit23 R S).toMonoidHom g.unit)⁻¹ :
          (S ⊗[R] (S ⊗[R] S))ˣ)
        ((Units.map (cechUnit12 R S).toMonoidHom g.unit)⁻¹ :
          (S ⊗[R] (S ⊗[R] S))ˣ)
    exact congrArg (fun a : (S ⊗[R] (S ⊗[R] S))ˣ => a.val) h'

@[simp] theorem CechUnitCocycle.inverse_unit (g : CechUnitCocycle R S) :
    (g.inverse R S).unit = g.unit⁻¹ := rfl

end Ladic
