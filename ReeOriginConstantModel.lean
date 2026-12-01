/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianScalarExtension
import ReeKummerScalarExtension
import ReeConstantChartTransitions
import ReeOriginResidueTransition

/-! The normalized origin transition in the tensor presentation of the
constant Gaussian residue model. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 160000

section Tensor
variable {R T C K C' K' : Type} [CommRing R] [CommRing T] [Algebra R T]
    [CommRing C] [CommRing K] [Algebra R C] [Algebra R K]
    [CommRing C'] [CommRing K'] [Algebra T C'] [Algebra T K']

/-- Scalar extension of the tensor of the two monic factors. -/
def reeTensorScalarExtension
    (ec : T ⊗[R] C ≃ₐ[T] C') (ek : T ⊗[R] K ≃ₐ[T] K') :
    T ⊗[R] (C ⊗[R] K) ≃ₐ[T] (C' ⊗[T] K') :=
  ((Algebra.TensorProduct.assoc R R T T C K).symm.trans
    (Algebra.TensorProduct.cancelBaseChange R T T (T ⊗[R] C) K).symm).trans
      (Algebra.TensorProduct.congr ec ek)

theorem reeTensorScalarExtension_tmul
    (ec : T ⊗[R] C ≃ₐ[T] C') (ek : T ⊗[R] K ≃ₐ[T] K')
    (x : T) (y : C) (z : K) :
    reeTensorScalarExtension ec ek (x ⊗ₜ[R] (y ⊗ₜ[R] z)) =
      ec (x ⊗ₜ[R] y) ⊗ₜ[T] ek (1 ⊗ₜ[R] z) := by
  simp only [reeTensorScalarExtension, AlgEquiv.trans_apply, Algebra.TensorProduct.assoc_symm_tmul,
    Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom]

theorem reeTensorScalarExtension_natural
    (r : R ≃+* R) (t : T ≃+* T)
    (a : C ≃+* C) (b : K ≃+* K) (a' : C' ≃+* C') (b' : K' ≃+* K')
    (p : (C ⊗[R] K) ≃+* (C ⊗[R] K)) (q : (C' ⊗[T] K') ≃+* (C' ⊗[T] K'))
    (hp : ∀ y z, p (y ⊗ₜ[R] z) = a y ⊗ₜ[R] b z)
    (hq : ∀ y z, q (y ⊗ₜ[T] z) = a' y ⊗ₜ[T] b' z)
    (ht : ∀ x : R, t (algebraMap R T x) = algebraMap R T (r x))
    (hmod : ∀ x : R, p (algebraMap R (C ⊗[R] K) x) = algebraMap R (C ⊗[R] K) (r x))
    (ec : T ⊗[R] C ≃ₐ[T] C') (ek : T ⊗[R] K ≃ₐ[T] K')
    (hc : ∀ x y, a' (ec (x ⊗ₜ[R] y)) = ec (t x ⊗ₜ[R] a y))
    (hk : ∀ x z, b' (ek (x ⊗ₜ[R] z)) = ek (t x ⊗ₜ[R] b z)) :
    q.toRingHom.comp (reeTensorScalarExtension ec ek).toRingHom =
      (reeTensorScalarExtension ec ek).toRingHom.comp
        (reeSemilinearTensorEquiv r t p ht hmod).toRingHom := by
  let E := reeTensorScalarExtension ec ek
  let U := reeSemilinearTensorEquiv r t p ht hmod
  have hu (x : T) (m : C ⊗[R] K) : U (x ⊗ₜ[R] m) = t x ⊗ₜ[R] p m :=
    reeSemilinearTensorEquiv_tmul r t p ht hmod x m
  apply RingHom.ext
  intro m
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x m =>
    change q (E (x ⊗ₜ[R] m)) = E (U (x ⊗ₜ[R] m))
    rw [hu]
    induction m using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add y z hy hz => simp only [map_add, TensorProduct.tmul_add, hy, hz]
    | tmul y z =>
      rw [hp]
      change q (reeTensorScalarExtension ec ek (x ⊗ₜ[R] (y ⊗ₜ[R] z))) =
        reeTensorScalarExtension ec ek (t x ⊗ₜ[R] (a y ⊗ₜ[R] b z))
      rw [reeTensorScalarExtension_tmul, reeTensorScalarExtension_tmul, hq, hc, hk, t.map_one]

/-- Scalar extension preserves the two commuting semilinear diagrams. -/
theorem reeTensorScalarExtension_natural_of_squares
    (r : R ≃+* R) (t : T ≃+* T)
    (a : C ≃+* C) (b : K ≃+* K) (a' : C' ≃+* C') (b' : K' ≃+* K')
    (p : (C ⊗[R] K) ≃+* (C ⊗[R] K)) (q : (C' ⊗[T] K') ≃+* (C' ⊗[T] K'))
    (hp : ∀ y z, p (y ⊗ₜ[R] z) = a y ⊗ₜ[R] b z)
    (hq : ∀ y z, q (y ⊗ₜ[T] z) = a' y ⊗ₜ[T] b' z)
    (ht : ∀ x : R, t (algebraMap R T x) = algebraMap R T (r x))
    (hmod : ∀ x : R, p (algebraMap R (C ⊗[R] K) x) = algebraMap R (C ⊗[R] K) (r x))
    (hc : ∀ x : R, a (algebraMap R C x) = algebraMap R C (r x))
    (hk : ∀ x : R, b (algebraMap R K x) = algebraMap R K (r x))
    (ec : T ⊗[R] C ≃ₐ[T] C') (ek : T ⊗[R] K ≃ₐ[T] K')
    (hC : a'.toRingHom.comp ec.toRingHom =
      ec.toRingHom.comp (reeSemilinearTensorEquiv r t a ht hc).toRingHom)
    (hK : b'.toRingHom.comp ek.toRingHom =
      ek.toRingHom.comp (reeSemilinearTensorEquiv r t b ht hk).toRingHom) :
    q.toRingHom.comp (reeTensorScalarExtension ec ek).toRingHom =
      (reeTensorScalarExtension ec ek).toRingHom.comp
        (reeSemilinearTensorEquiv r t p ht hmod).toRingHom :=
  reeTensorScalarExtension_natural r t a b a' b' p q hp hq ht hmod ec ek
    (reeSemilinearTensor_square_tmul r t a ht hc ec.toRingHom ec.toRingHom a'.toRingHom hC)
    (reeSemilinearTensor_square_tmul r t b ht hk ek.toRingHom ek.toRingHom b'.toRingHom hK)

end Tensor

variable {L k : Type} [Field L] [CharP L 3] [Field k] [CharP k 3]
variable (v : Valuation L NNReal) (constants : k →+* L)

local notation "G" => unitGaussCompletion v
local notation "φ" => polynomialUnitGaussEmbedding v
local notation "AC" => PrimeASAlgebra 3 (X : k[X])
local notation "AQ" => QuadraticKummerAlgebra (X : k[X])
local notation "GC" => PrimeASAlgebra 3 (φ X)
local notation "GQ" => QuadraticKummerAlgebra (φ X)
local notation "ρ" => reeSignedPolynomial (RingEquiv.refl k) false

private instance reeOriginGauss_nontrivial : Nontrivial G := by
  refine nontrivial_of_ne (1 : G) 0 ?_
  intro h
  have h1 := unitGaussCoordinateNorm_one v
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem phase_origin :
    letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
    algebraMap k[X] G (X : k[X]) = φ X := by
  change φ ((X : k[X]).map constants) = φ X
  rw [Polynomial.map_X]

def reeOriginConstantModel :
    constantPullback v constants (OriginResidue k) ≃ₐ[G] reeOriginPureAlgebra v := by
  letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
  exact reeTensorScalarExtension
    (gaussianScalarExtension (X : k[X]) (φ X) (phase_origin v constants))
    (kummerScalarExtension (X : k[X]) (φ X) (phase_origin v constants))

end Ree.LaurentTower
