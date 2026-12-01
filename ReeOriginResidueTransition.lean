/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeOriginPureAction

/-! The residue tensor transition on the origin chart. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {k : Type} [Field k] [CharP k 3]
local notation "AC" => PrimeASAlgebra 3 (X : k[X])
local notation "AQ" => QuadraticKummerAlgebra (X : k[X])
local notation "ρ" => reeSignedPolynomial (RingEquiv.refl k) false

theorem originResidue_input : (ρ : k[X] ≃+* k[X]) X = X := by
  change (X : k[X]).map (RingHom.id k) = X
  rw [Polynomial.map_id]

def reeOriginResidueTransition (sign : Bool) (d : ZMod 3) : OriginResidue k ≃+* OriginResidue k :=
  reeSemilinearTensorEquiv ρ
    (reeGaussianASAction (X : k[X]) ρ originResidue_input d)
    (reeGaussianKummerAction (X : k[X]) ρ originResidue_input sign)
    (reeGaussianASAction_base (X : k[X]) ρ originResidue_input d)
    (reeGaussianKummerAction_base (X : k[X]) ρ originResidue_input sign)

theorem reeOriginResidueTransition_base (sign : Bool) (d : ZMod 3) (p : k[X]) :
    reeOriginResidueTransition (k := k) sign d (algebraMap k[X] (OriginResidue k) p) =
      algebraMap k[X] (OriginResidue k) (ρ p) := by
  change reeOriginResidueTransition (k := k) sign d
    (algebraMap k[X] AC p ⊗ₜ[k[X]] (1 : AQ)) = _
  rw [reeOriginResidueTransition, reeSemilinearTensorEquiv_tmul,
    reeGaussianASAction_base, map_one]
  rfl

end Ree.LaurentTower
