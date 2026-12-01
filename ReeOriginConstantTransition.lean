/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeOriginConstantModel
import ReeConstantChartTransitions
import ReeCriticalConstantModel
import ReeModelComparison

/-! The normalized origin transition in the tensor presentation of the
constant Gaussian residue model. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 460000
set_option maxRecDepth 1200
set_option Elab.async false
set_option synthInstance.maxHeartbeats 160000

variable {L k : Type} [Field L] [CharP L 3] [Field k] [CharP k 3]
variable (v : Valuation L NNReal) (constants : k →+* L)

local notation "G" => unitGaussCompletion v
local notation "φ" => polynomialUnitGaussEmbedding v
local notation "AC" => PrimeASAlgebra 3 (X : k[X])
local notation "AQ" => QuadraticKummerAlgebra (X : k[X])
local notation "GC" => PrimeASAlgebra 3 (φ X)
local notation "GQ" => QuadraticKummerAlgebra (φ X)
local notation "ρ" => reeSignedPolynomial (RingEquiv.refl k) false

private instance gauss_nontrivial : Nontrivial G := reeGauss_nontrivial v

variable (units : ∀ x : k, x ≠ 0 → v (constants x) = 1)
variable (σ : L ≃+* L) (hv : ∀ x : L, v (σ x) = v x)
variable (fix : ∀ x : k, σ (constants x) = constants x)
variable (sign : Bool) (d : ZMod 3)
local notation "γ" => reeGaussSignedAction v σ hv false

private theorem gamma_input : γ (φ X) = φ X := by
  rw [reeGaussSignedAction_embedding]
  change φ (((X : L[X]).map σ.toRingHom)) = _
  rw [Polynomial.map_X]

private abbrev originConstantG (_ : k →+* L) := unitGaussCompletion v
local notation "T" => originConstantG v constants
local instance originConstantAlg : Algebra k[X] T :=
  ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra

include units fix in
private theorem originConstantBase (x : k[X]) :
    γ (algebraMap k[X] T x) = algebraMap k[X] T (ρ x) :=
  congrArg Subtype.val (reeGaussSignedIntegral_section v σ hv constants fix units false x)

local notation "base" => originConstantBase v constants units σ hv fix
local notation "f" => reeGaussianASAction (X : k[X]) ρ originResidue_input d
local notation "g" => reeGaussianKummerAction (X : k[X]) ρ originResidue_input sign
local notation "F" => reeGaussianASAction (φ X) γ (gamma_input v σ hv) d
local notation "H" => reeGaussianKummerAction (φ X) γ (gamma_input v σ hv) sign
local notation "P" => reeOriginResidueTransition (k := k) sign d
local notation "Q" => reeOriginPureAction v σ hv sign d
local notation "ec" => @gaussianScalarExtension (k[X]) T _ _ (originConstantAlg (v := v) constants)
  (X : k[X]) (φ X) (phase_origin v constants)
local notation "ek" => @kummerScalarExtension (k[X]) T _ _ (originConstantAlg (v := v) constants)
  (X : k[X]) (φ X) (phase_origin v constants)
local notation "C" => @reeTensorScalarExtension (k[X]) T AC AQ GC GQ _ _ (originConstantAlg (v := v) constants)
  _ _ _ _ _ _ _ _ ec ek
local notation "U" => @reeSemilinearTensorEquiv (k[X]) (k[X]) T (OriginResidue k) T (OriginResidue k)
  _ _ _ _ _ _ (originConstantAlg (v := v) constants) _ (originConstantAlg (v := v) constants) _
  ρ γ P base (reeOriginResidueTransition_base sign d)

private theorem originConstantModel_eq :
    reeOriginConstantModel v constants = C := rfl

private theorem originCanonicalAction_eq :
    reeCanonicalConstantAction v constants units σ hv fix false P
      (reeOriginResidueTransition_base sign d) = U := rfl

private theorem originCoreSquare :
    (Q).toRingHom.comp (C).toRingHom = (C).toRingHom.comp (U).toRingHom := by
  have c := @gaussianScalarExtension_natural (k[X]) T _ _ (originConstantAlg (v := v) constants) _ _ _ _
    (X : k[X]) (φ X) (phase_origin v constants)
    ρ γ originResidue_input (gamma_input v σ hv) d base
  have h := @kummerScalarExtension_natural (k[X]) T _ _ (originConstantAlg (v := v) constants)
    (X : k[X]) (φ X) (phase_origin v constants)
    ρ γ originResidue_input (gamma_input v σ hv) sign base
  have Pmul (y : AC) (z : AQ) : P (y ⊗ₜ[k[X]] z) = f y ⊗ₜ[k[X]] g z :=
    reeSemilinearTensorEquiv_tmul ρ f g
      (reeGaussianASAction_base (X : k[X]) ρ originResidue_input d)
      (reeGaussianKummerAction_base (X : k[X]) ρ originResidue_input sign) y z
  have Qmul (y : GC) (z : GQ) : Q (y ⊗ₜ[G] z) = F y ⊗ₜ[G] H z :=
    reeSemilinearTensorEquiv_tmul γ F H
      (reeGaussianASAction_base (φ X) γ (gamma_input v σ hv) d)
      (reeGaussianKummerAction_base (φ X) γ (gamma_input v σ hv) sign) y z
  exact @reeTensorScalarExtension_natural_of_squares (k[X]) T AC AQ GC GQ _ _ (originConstantAlg (v := v) constants) _ _ _ _ _ _ _ _ ρ γ
    f g F H P Q Pmul Qmul base
    (reeOriginResidueTransition_base sign d)
    (reeGaussianASAction_base (X : k[X]) ρ originResidue_input d)
    (reeGaussianKummerAction_base (X : k[X]) ρ originResidue_input sign)
    ec ek c h

/-- The origin action and its signed residue action agree under the
specified constant tensor base change. -/
theorem reeOriginConstantModel_natural :
    (Q).toRingHom.comp (reeOriginConstantModel v constants).toRingHom =
      (reeOriginConstantModel v constants).toRingHom.comp
        (reeCanonicalConstantAction v constants units σ hv fix false P
          (reeOriginResidueTransition_base sign d)).toRingHom := by
  apply reeModelSquare_congr
    (congrArg (fun e => e.toRingHom) (originConstantModel_eq v constants))
    (congrArg RingEquiv.toRingHom (originCanonicalAction_eq v constants units σ hv fix sign d))
    rfl
  exact originCoreSquare v constants units σ hv fix sign d

end Ree.LaurentTower
