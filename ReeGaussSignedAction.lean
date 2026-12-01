/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecialization
import Ladic.UnitGaussCoupledSignAction

/-! The signed substitutions on the common completed Gauss line and
their action on the power-bounded quotient. -/

noncomputable section
namespace Ree.LaurentTower

open Ladic Polynomial Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

variable {L k : Type} [Field L] [Field k]
variable (v : Valuation L NNReal) (σ : L ≃+* L) (hv : ∀ x : L, v (σ x) = v x)

local notation "G" => unitGaussCompletion v
local notation "φ" => polynomialUnitGaussEmbedding v

private def unitGaussReflection : G ≃+* G :=
  unitGaussCoupledCompletionEquiv v (RingEquiv.refl L) (fun _ => rfl)

/-- The completed sign substitution is an isometric semilinear
automorphism, constructed from the coupled sign map. -/
def reeGaussSignedAction (sign : Bool) : G ≃+* G :=
  if sign then unitGaussCoupledCompletionEquiv v σ hv
  else (unitGaussReflection v).trans (unitGaussCoupledCompletionEquiv v σ hv)

theorem reeGaussSignedAction_isometry (sign : Bool) : Isometry (reeGaussSignedAction v σ hv sign) := by
  cases sign
  · exact (unitGaussCoupledCompletion_isometry v σ hv).comp
      (unitGaussCoupledCompletion_isometry v (RingEquiv.refl L) (fun _ => rfl))
  · exact unitGaussCoupledCompletion_isometry v σ hv

def reeSignedPolynomial (sign : Bool) : L[X] ≃+* L[X] :=
  if sign then unitGaussCoupledPolynomialEquiv σ else Polynomial.mapEquiv σ

theorem reeGaussSignedAction_embedding (sign : Bool) (p : L[X]) :
    reeGaussSignedAction v σ hv sign (φ p) = φ (reeSignedPolynomial σ sign p) := by
  cases sign
  · change unitGaussCoupledCompletionEquiv v σ hv (unitGaussReflection v (φ p)) = _
    rw [unitGaussReflection, unitGaussCoupledCompletion_embedding, unitGaussCoupledCompletion_embedding]
    congr 1
    simp only [unitGaussCoupledPolynomial_apply, Polynomial.map_comp, Polynomial.map_neg,
      Polynomial.map_X, Polynomial.map_map]
    change ((p.map σ.toRingHom).comp (-X)).comp (-X) = p.map σ.toRingHom
    rw [comp_assoc, neg_comp, X_comp, neg_neg, comp_X]
  · exact unitGaussCoupledCompletion_embedding v σ hv p

/-- The induced map on the closed unit subring. -/
def reeGaussSignedIntegral (sign : Bool) : integralGauss v ≃+* integralGauss v := by
  let f := reeGaussSignedAction v σ hv sign
  have hf (x : G) : ‖f x‖ = ‖x‖ :=
    (AddMonoidHomClass.isometry_iff_norm f).mp (reeGaussSignedAction_isometry v σ hv sign) x
  exact
    { toFun := fun x => ⟨f x, by
        change ‖f x‖ ≤ 1
        rw [hf]
        exact x.property⟩
      invFun := fun x => ⟨f.symm x, by
        change ‖f.symm x‖ ≤ 1
        rw [← hf, RingEquiv.apply_symm_apply]
        exact x.property⟩
      left_inv := fun x => Subtype.ext (f.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (f.apply_symm_apply x)
      map_mul' := fun x y => Subtype.ext (f.map_mul x y)
      map_add' := fun x y => Subtype.ext (f.map_add x y) }

variable (constants : k →+* L) (fix : ∀ x : k, σ (constants x) = constants x)
variable (units : ∀ x : k, x ≠ 0 → v (constants x) = 1)
variable (red : GaussSectionReduction v constants units)

include fix in
theorem reeGaussSignedIntegral_section (sign : Bool) (p : k[X]) :
    reeGaussSignedIntegral v σ hv sign (integralGaussConstants v constants units p) =
      integralGaussConstants v constants units (reeSignedPolynomial (RingEquiv.refl k) sign p) := by
  apply Subtype.ext
  change reeGaussSignedAction v σ hv sign (φ (p.map constants)) =
    φ ((reeSignedPolynomial (RingEquiv.refl k) sign p).map constants)
  rw [reeGaussSignedAction_embedding]
  congr 1
  have fixed : σ.toRingHom.comp constants = constants := RingHom.ext fix
  cases sign
  · change (p.map constants).map σ.toRingHom = _
    rw [Polynomial.map_map, fixed]
    change _ = (p.map (RingHom.id k)).map constants
    rw [Polynomial.map_id]
  · simp only [reeSignedPolynomial, Bool.true_eq, ↓reduceIte, unitGaussCoupledPolynomial_apply,
      Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_map, fixed]
    rfl

include fix

/-- The signed map is compatible with the strict-norm quotient. -/
theorem reeGaussSignedIntegral_reduce (sign : Bool) :
    red.reduce.comp (reeGaussSignedIntegral v σ hv sign).toRingHom =
      (reeSignedPolynomial (RingEquiv.refl k) sign).toRingHom.comp red.reduce := by
  apply RingHom.ext
  intro x
  let f := reeGaussSignedIntegral v σ hv sign
  let g := reeSignedPolynomial (RingEquiv.refl k) sign
  let p := red.reduce x
  let z := integralGaussConstants v constants units p
  have hz : red.reduce z = p := RingHom.congr_fun red.fixesSection p
  have mem : x - z ∈ RingHom.ker red.reduce := by
    change red.reduce (x - z) = 0
    simp only [map_sub, hz, p, sub_self]
  have fmem : f (x - z) ∈ RingHom.ker red.reduce := by
    rw [red.kernel] at mem ⊢
    change ‖(reeGaussSignedAction v σ hv sign) ((x - z : integralGauss v) : G)‖ < 1
    have hn := (AddMonoidHomClass.isometry_iff_norm (reeGaussSignedAction v σ hv sign)).mp
      (reeGaussSignedAction_isometry v σ hv sign) ((x - z : integralGauss v) : G)
    rw [hn]
    exact mem
  have eq : red.reduce (f x) = red.reduce (f z) := by
    change red.reduce (f (x - z)) = 0 at fmem
    rw [map_sub, map_sub, sub_eq_zero] at fmem
    exact fmem
  change red.reduce (f x) = g p
  rw [eq]
  change red.reduce (reeGaussSignedIntegral v σ hv sign
    (integralGaussConstants v constants units p)) = _
  rw [reeGaussSignedIntegral_section v σ hv constants fix units]
  exact RingHom.congr_fun red.fixesSection (g p)

end Ree.LaurentTower
