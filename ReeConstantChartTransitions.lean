/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussSignedAction
import ReeSemilinearTensor

/-! On each constant chart, a signed coefficient map and a polynomial
residue map act on the integral ring and its two fibres. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 450000

variable {L k : Type} [Field L] [Field k]
variable (v : Valuation L NNReal) (constants : k →+* L)
variable (units : ∀ x : k, x ≠ 0 → v (constants x) = 1)
variable (red : GaussSectionReduction v constants units)

private abbrev constantG (_ : k →+* L) := unitGaussCompletion v
private abbrev constantO (constants : k →+* L)
    (_ : ∀ x : k, x ≠ 0 → v (constants x) = 1) := integralGauss v
local notation "G" => constantG v constants
local notation "O" => constantO v constants units
local notation "R" => k[X]

local instance : Algebra R G :=
  ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom constants)).toAlgebra
local instance : Algebra R O := (integralGaussConstants v constants units).toAlgebra

variable (σ : L ≃+* L) (hv : ∀ x : L, v (σ x) = v x)
variable (fix : ∀ x : k, σ (constants x) = constants x) (sign : Bool)
local notation "γ" => reeGaussSignedAction v σ hv sign
local notation "γ₀" => reeGaussSignedIntegral v σ hv sign
local notation "ε" => reeSignedPolynomial (RingEquiv.refl k) sign

include units fix in
private theorem reeGaussSignedAction_base (p : R) :
    γ (algebraMap R G p) = algebraMap R G (ε p) := by
  exact congrArg Subtype.val (reeGaussSignedIntegral_section v σ hv constants fix units sign p)

variable {A B : Type} [CommRing A] [CommRing B] [Algebra k[X] A] [Algebra k[X] B]
variable (a : A ≃+* B)
variable (ha : ∀ p : k[X], a (algebraMap k[X] A p) =
  algebraMap k[X] B (reeSignedPolynomial (RingEquiv.refl k) sign p))

/-- The lifted action on the power-bounded constant tensor product. -/
def reeIntegralConstantAction : (O ⊗[R] A) ≃+* (O ⊗[R] B) :=
  reeSemilinearTensorEquiv ε γ₀ a
    (reeGaussSignedIntegral_section v σ hv constants fix units sign) ha

/-- The lifted action after going to the generic fibre. -/
def reeGenericConstantAction : (G ⊗[R] A) ≃+* (G ⊗[R] B) :=
  reeSemilinearTensorEquiv ε γ a (reeGaussSignedAction_base v constants units σ hv fix sign) ha

def reeCanonicalConstantAction :
    constantPullback v constants A ≃+* constantPullback v constants B :=
  reeGenericConstantAction v constants units σ hv fix sign a ha

private def inclusion : O →ₐ[R] G :=
  { toRingHom := (integralGauss v).subtype
    commutes' := fun _ => rfl }

private def reduce : O →ₐ[R] R :=
  { toRingHom := red.reduce
    commutes' := fun p => RingHom.congr_fun red.fixesSection p }

def reeConstantInclusion (D : Type) [CommRing D] [Algebra R D] : (O ⊗[R] D) →+* (G ⊗[R] D) :=
  (Algebra.TensorProduct.map (S := R) (inclusion v constants units) (AlgHom.id R D)).toRingHom

def reeConstantReduction (D : Type) [CommRing D] [Algebra R D] : (O ⊗[R] D) →+* D := by
  letI : Algebra k[X] k[X] := Algebra.id _
  exact (Algebra.TensorProduct.lid R D).toRingHom.comp
    (Algebra.TensorProduct.map (S := R) (reduce v constants units red) (AlgHom.id R D)).toRingHom

/-- Genericization respects the same action on the constant model. -/
theorem reeConstantAction_integralSquare :
    (reeGenericConstantAction v constants units σ hv fix sign a ha).toRingHom.comp
        (reeConstantInclusion v constants units A) =
      (reeConstantInclusion v constants units B).comp
        (reeIntegralConstantAction v constants units σ hv fix sign a ha).toRingHom := by
  apply RingHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    change reeGenericConstantAction v constants units σ hv fix sign a ha
      (((x : O) : G) ⊗ₜ[R] y) =
        reeConstantInclusion v constants units B
          (reeIntegralConstantAction v constants units σ hv fix sign a ha (x ⊗ₜ[R] y))
    rw [reeGenericConstantAction, reeIntegralConstantAction, reeSemilinearTensorEquiv_tmul,
      reeSemilinearTensorEquiv_tmul]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Reduction respects the very same action, including the chart coordinate
sign on the polynomial section. -/
theorem reeConstantAction_residueSquare :
    a.toRingHom.comp (reeConstantReduction v constants units red A) =
      (reeConstantReduction v constants units red B).comp
        (reeIntegralConstantAction v constants units σ hv fix sign a ha).toRingHom := by
  apply RingHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    have h := RingHom.congr_fun (reeGaussSignedIntegral_reduce v σ hv constants fix units red sign) x
    change red.reduce (γ₀ x) = ε (red.reduce x) at h
    change a (red.reduce x • y) =
      reeConstantReduction v constants units red B
        (reeIntegralConstantAction v constants units σ hv fix sign a ha (x ⊗ₜ[R] y))
    rw [reeIntegralConstantAction, reeSemilinearTensorEquiv_tmul]
    change a (red.reduce x • y) = red.reduce (γ₀ x) • a y
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ha, h]
  | add x y hx hy => simp only [map_add, hx, hy]

end Ree.LaurentTower
