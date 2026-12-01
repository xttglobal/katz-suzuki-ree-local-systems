/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCriticalConstantModel
import ReeConstantChartTransitions
import ReeModelComparison
import ReeGaussianPairedScalarExtension

/-! The normalized critical transition in the tensor presentation of the
canonical power-bounded Gaussian model. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000
set_option maxRecDepth 1100
set_option Elab.async false
set_option synthInstance.maxHeartbeats 220000

variable {L k : Type} [Field L] [CharP L 3] [Field k] [CharP k 3]
variable (v : Valuation L NNReal) (constants : k →+* L)
private abbrev criticalConstantG (_ : k →+* L) := unitGaussCompletion v
local notation "G" => criticalConstantG v constants
local notation "R" => k[X]
local notation "φ" => polynomialUnitGaussEmbedding v
local notation "A" => PrimeASAlgebra 3 (X^2 : k[X])
local notation "B" => PrimeASAlgebra 3 (φ (X^2))

private instance gauss_nontrivial : Nontrivial G := reeGauss_nontrivial v

variable (units : ∀ x : k, x ≠ 0 → v (constants x) = 1)
variable (σ : L ≃+* L) (hv : ∀ x : L, v (σ x) = v x)
variable (fix : ∀ x : k, σ (constants x) = constants x)
variable (coordinateSign sheetSign : Bool) (d : ZMod 3)

local notation "ε" => reeSignedPolynomial (RingEquiv.refl k) coordinateSign
local notation "γ" => reeGaussSignedAction v σ hv coordinateSign

local instance constantAlgebra : Algebra k[X] G :=
  ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra

include units fix in
private theorem criticalConstantBase (x : k[X]) :
    γ (algebraMap k[X] G x) = algebraMap k[X] G (ε x) :=
  congrArg Subtype.val (reeGaussSignedIntegral_section v σ hv constants fix units coordinateSign x)

local notation "f" => reeGaussianASAction (X^2 : k[X]) ε
  (reeSignedPolynomial_square k coordinateSign) d
local notation "F" => reeGaussianASAction (φ (X^2)) γ
  (reeGaussSignedAction_square v σ hv coordinateSign) d
local notation "H" => reeGaussianASAction_base (X^2 : k[X]) ε
  (reeSignedPolynomial_square k coordinateSign) d
local notation "E" => criticalGaussianFactor v constants
local notation "base" => criticalConstantBase v constants units σ hv fix coordinateSign
local notation "U" => @reeSemilinearTensorEquiv (k[X]) (k[X]) G (A × A) G (A × A)
  _ _ _ _ _ _ (constantAlgebra (v := v) constants) _
  (constantAlgebra (v := v) constants) _ ε γ (reePairedAction f sheetSign) base
  (reePairedAction_base ε f sheetSign H)
local notation "PE" => @reePairedScalarExtension (k[X]) G A B _ _ _ _
  (constantAlgebra (v := v) constants) _ _ E

private theorem criticalPureAction_eq :
    reeCriticalPureAction v σ hv coordinateSign sheetSign d =
      reePairedAction (criticalPureASAction v σ hv coordinateSign d) sheetSign :=
  rfl

private theorem criticalConstantModel_eq :
    reeCriticalConstantModel v constants = PE :=
  rfl

private theorem criticalCanonicalAction_eq :
    reeCanonicalConstantAction v constants units σ hv fix coordinateSign
      (reeCriticalResidueAction k coordinateSign sheetSign d)
      (reeCriticalResidueAction_base k coordinateSign sheetSign d) = U :=
  rfl

include units fix in
private def criticalCoreSquareRaw :=
  @gaussianPairedScalarExtension_natural (k[X]) G _ _ (constantAlgebra (v := v) constants) _ _ _ _
    (X^2 : k[X]) (φ (X^2)) (constantGaussPhase v constants) ε γ
    (reeSignedPolynomial_square k coordinateSign)
    (reeGaussSignedAction_square v σ hv coordinateSign) d sheetSign base

/-- The Gauss action and its signed residue action agree under the
specified constant base change of the two critical factors. -/
theorem reeCriticalConstantModel_natural :
    (reeCriticalPureAction v σ hv coordinateSign sheetSign d).toRingHom.comp
      (reeCriticalConstantModel v constants).toRingHom =
      (reeCriticalConstantModel v constants).toRingHom.comp
        (reeCanonicalConstantAction v constants units σ hv fix coordinateSign
          (reeCriticalResidueAction k coordinateSign sheetSign d)
          (reeCriticalResidueAction_base k coordinateSign sheetSign d)).toRingHom := by
  apply reeModelSquare_congr
    (congrArg (fun e => e.toRingHom) (criticalConstantModel_eq v constants))
    (congrArg RingEquiv.toRingHom (criticalCanonicalAction_eq v constants units σ hv fix coordinateSign sheetSign d))
    (congrArg RingEquiv.toRingHom (criticalPureAction_eq v σ hv coordinateSign sheetSign d))
  exact criticalCoreSquareRaw v constants units σ hv fix coordinateSign sheetSign d

end Ree.LaurentTower
