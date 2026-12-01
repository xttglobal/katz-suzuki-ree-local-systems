/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianResidueActions
import ReeSemilinearTensor
import ReeOriginTransitionScalars

/-! The signed origin Gaussian transition acts on both monic factors over
the Gauss coefficient map. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

section Coefficients

variable {R : Type} [CommRing R] (f : R)
variable (r : R ≃+* R) (hf : r f = f)

def reeGaussianKummerAction (sign : Bool) : QuadraticKummerAlgebra f ≃+* QuadraticKummerAlgebra f := by
  let p := quadraticKummerPolynomial f
  refine (AdjoinRoot.mapRingEquiv r p p ?_).trans
    (if sign then (quadraticKummerDeckEquiv f (-1)).toRingEquiv else RingEquiv.refl _)
  simp only [p, quadraticKummerPolynomial, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  change Associated (X^2 - C (r f)) (X^2 - C f)
  rw [hf]

theorem reeGaussianKummerAction_base (sign : Bool) (x : R) :
    reeGaussianKummerAction f r hf sign (algebraMap R (QuadraticKummerAlgebra f) x) =
      algebraMap R (QuadraticKummerAlgebra f) (r x) := by
  simp only [reeGaussianKummerAction, RingEquiv.trans_apply, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_of]
  cases sign
  · rfl
  · exact (quadraticKummerDeckEquiv f (-1)).commutes (r x)

theorem reeGaussianKummerAction_root (sign : Bool) :
    reeGaussianKummerAction f r hf sign (quadraticKummerGenerator f) =
      if sign then -(quadraticKummerGenerator f) else quadraticKummerGenerator f := by
  simp only [reeGaussianKummerAction, RingEquiv.trans_apply, quadraticKummerGenerator,
    AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_root]
  cases sign
  · rfl
  · change quadraticKummerDeck f (-1) (quadraticKummerGenerator f) =
      -(quadraticKummerGenerator f)
    rw [quadraticKummerDeck_generator]
    norm_num

end Coefficients

variable {L : Type} [Field L] [CharP L 3]
variable (v : Valuation L NNReal) (σ : L ≃+* L) (hv : ∀ x : L, v (σ x) = v x)

local notation "G" => unitGaussCompletion v
local notation "φ" => polynomialUnitGaussEmbedding v
local notation "γ" => reeGaussSignedAction v σ hv false
local notation "B" => PrimeASAlgebra 3 (φ X)
local notation "Kq" => QuadraticKummerAlgebra (φ X)

private theorem originGauss_fixed : γ (φ X) = φ X := by
  rw [reeGaussSignedAction_embedding]
  change φ (((X : L[X]).map σ.toRingHom)) = _
  rw [Polynomial.map_X]

private instance originGauss_nontrivial : Nontrivial G := by
  refine nontrivial_of_ne (1 : G) 0 ?_
  intro h
  have h1 := unitGaussCoordinateNorm_one v
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

abbrev reeOriginPureAlgebra := B ⊗[G] Kq

/-- The normalized origin residue action on the generic Gaussian algebra. -/
def reeOriginPureAction (sign : Bool) (d : ZMod 3) :
    reeOriginPureAlgebra v ≃+* reeOriginPureAlgebra v :=
  reeSemilinearTensorEquiv γ
    (reeGaussianASAction (φ X) γ (originGauss_fixed v σ hv) d)
    (reeGaussianKummerAction (φ X) γ (originGauss_fixed v σ hv) sign)
    (reeGaussianASAction_base (φ X) γ (originGauss_fixed v σ hv) d)
    (reeGaussianKummerAction_base (φ X) γ (originGauss_fixed v σ hv) sign)

theorem reeOriginPureAction_base (sign : Bool) (d : ZMod 3) (x : G) :
    reeOriginPureAction v σ hv sign d (algebraMap G (reeOriginPureAlgebra v) x) =
      algebraMap G (reeOriginPureAlgebra v) (γ x) := by
  change reeOriginPureAction v σ hv sign d ((algebraMap G B x) ⊗ₜ[G] (1 : Kq)) = _
  rw [reeOriginPureAction, reeSemilinearTensorEquiv_tmul, reeGaussianASAction_base, map_one]
  rfl

theorem reeOriginPureAction_cubic (sign : Bool) (d : ZMod 3) (g : G) :
    reeOriginPureAction v σ hv sign d
      ((primeASGenerator 3 (φ X) + algebraMap G B g) ⊗ₜ[G] (1 : Kq)) =
      (primeASGenerator 3 (φ X) + algebraMap G B (primeASConstant 3 d + γ g)) ⊗ₜ[G] (1 : Kq) := by
  rw [reeOriginPureAction, reeSemilinearTensorEquiv_tmul, map_add, reeGaussianASAction_root,
    reeGaussianASAction_base, map_one, add_assoc, ← map_add]

theorem reeOriginPureAction_quadratic (sign : Bool) (d : ZMod 3) (x : G) :
    reeOriginPureAction v σ hv sign d
      ((1 : B) ⊗ₜ[G] (algebraMap G Kq x * quadraticKummerGenerator (φ X))) =
      (1 : B) ⊗ₜ[G] (algebraMap G Kq (γ x) *
        if sign then -(quadraticKummerGenerator (φ X)) else quadraticKummerGenerator (φ X)) := by
  rw [reeOriginPureAction, reeSemilinearTensorEquiv_tmul, map_one, map_mul,
    reeGaussianKummerAction_base, reeGaussianKummerAction_root]

end Ree.LaurentTower
