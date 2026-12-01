/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeOriginConstantModel
import ReeCriticalConstantModel
import ReeOriginAmbientSquare
import ReeExactCriticalTransitions
import ReeModelComparison

/-! A fixed constant model on every Ree chart. The same choices are used
for the original affine algebra, reduction, and specialization. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 420000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 160000

variable {n : ℕ} (hn : 1 ≤ n)
variable {L k : Type} [Field L] [CharP L 3] [IsAlgClosed L] [Field k] [CharP k 3]
    [Algebra (firstField n) L]
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]
variable (constants : k →+* L) (tower : Extension n →+* L)
variable (ht : ∀ x : firstField n, tower (x : Extension n) = algebraMap (firstField n) L x)

local notation "s" => tower (originalClusterS n)
local notation "Aorig" => OriginalLocalFourierProductAlgebra n s
local notation "G" => unitGaussCompletion v
local notation "cs" => geometryCentres hn tower
local notation "rs" => geometryScales hn v constants tower ht

def originalChartPoleUnit : Lˣ :=
  Units.mk0 s (by
    intro hz
    have h := geometryChart_pole_value v tower ht
    rw [hz, map_zero] at h
    exact (not_lt_of_ge zero_le_one) h)

local notation "sv" => originalChartPoleUnit v tower ht

private theorem originCoordinate_choice :
    coordinate v (cs none) (rs none) = originProductDiscMap v n s := by
  apply RingHom.ext
  intro x
  change polynomialUnitGaussEmbedding v (x.comp (C 0 + C ((s^a n)⁻¹) * X)) =
    polynomialUnitGaussEmbedding v (x.comp (C ((s^a n)⁻¹) * X))
  rw [map_zero, zero_add]

private def originalChosenOriginPure :
    ReeCoordinateEquiv v Aorig (reeOriginPureAlgebra v) (originProductDiscMap v n s) :=
  originalOriginProductDiscEquiv v n s (sv).ne_zero (geometryChart_pole_value v tower ht)

private def originalChosenOriginConstant :
    ReeCoordinateEquiv v Aorig (constantPullback v constants (OriginResidue k))
      (originProductDiscMap v n s) :=
  (originalChosenOriginPure v tower ht).trans (reeOriginConstantModel v constants).symm

private def originalChosenAtOrigin :
    ChartModelEquiv v constants (cs none) (rs none) Aorig (OriginResidue k) :=
  Eq.mp (congrArg (ReeCoordinateEquiv v Aorig (constantPullback v constants (OriginResidue k)))
      (originCoordinate_choice hn v constants tower ht).symm)
    (originalChosenOriginConstant v constants tower ht)

private def originalChosenCriticalPure (i : ReeCriticalLabel n) :
    finitePullback v (cs (some i)) (rs (some i)) Aorig ≃ₐ[G]
      (PrimeASAlgebra 3 (polynomialUnitGaussEmbedding v (X^2))) ×
      (PrimeASAlgebra 3 (polynomialUnitGaussEmbedding v (X^2))) := by
  letI : Algebra L[X] G := (coordinate v (cs (some i)) (rs (some i))).toAlgebra
  exact (originalExactCriticalGaussian hn v constants tower ht i).equiv

private def originalChosenAtCritical (i : ReeCriticalLabel n) :
    ChartModelEquiv v constants (cs (some i)) (rs (some i)) Aorig (CriticalResidue k) :=
  (originalChosenCriticalPure hn v constants tower ht i).trans (reeCriticalConstantModel v constants).symm

/-- The chosen origin model and every chosen labelled critical pair. -/
def originalReeChosenModels (i : ChartLabels n) :
    ChartModelEquiv v constants (cs i) (rs i) Aorig (ReeChartResidue n k i) :=
  match i with
  | none => originalChosenAtOrigin hn v constants tower ht
  | some i => originalChosenAtCritical hn v constants tower ht i

/-- Ring restriction by the chart coordinate. -/
def originalReeChartRestriction (i : ChartLabels n) :
    Aorig →+* finitePullback v (cs i) (rs i) Aorig := by
  letI : Algebra L[X] G := (coordinate v (cs i) (rs i)).toAlgebra
  exact (Algebra.TensorProduct.includeRight (R := L[X]) (A := G) (B := Aorig)).toRingHom

theorem originalReeChosenOriginRestriction :
    (originalReeChosenModels hn v constants tower ht none).toRingHom.comp
      (originalReeChartRestriction hn v constants tower ht none) =
      (reeOriginConstantModel v constants).symm.toRingHom.comp
        (originalOriginPureRestrict v n sv (geometryChart_pole_value v tower ht)) := by
  let f := originProductDiscMap v n s
  let g := coordinate v (cs none) (rs none)
  let eq : f = g := (originCoordinate_choice hn v constants tower ht).symm
  let C := constantPullback v constants (OriginResidue k)
  let P := originalChosenOriginPure v tower ht
  let Q := (reeOriginConstantModel v constants).symm
  let E := originalChosenOriginConstant v constants tower ht
  change reeCoordinateRestriction v Aorig C g (Eq.mp (congrArg (ReeCoordinateEquiv v Aorig C) eq) E) =
    Q.toRingHom.comp (reeCoordinateRestriction v Aorig (reeOriginPureAlgebra v) f P)
  calc
    _ = reeCoordinateRestriction v Aorig C f E :=
      reeCoordinateRestriction_congr v Aorig C f g eq E
    _ = _ := reeCoordinateRestriction_trans v Aorig (reeOriginPureAlgebra v) f P Q

theorem originalReeChosenCriticalRestriction (i : ReeCriticalLabel n) :
    (originalReeChosenModels hn v constants tower ht (some i)).toRingHom.comp
      (originalReeChartRestriction hn v constants tower ht (some i)) =
      (reeCriticalConstantModel v constants).symm.toRingHom.comp
        (reeCriticalGaussianRestrict v n s (originalExactCriticalGaussian hn v constants tower ht i)) := by
  let f := coordinate v (cs (some i)) (rs (some i))
  let E := originalChosenCriticalPure hn v constants tower ht i
  let F := (reeCriticalConstantModel v constants).symm
  change reeCoordinateRestriction v Aorig _ f (E.trans F) =
    F.toRingHom.comp (reeCoordinateRestriction v Aorig _ f E)
  exact reeCoordinateRestriction_trans v Aorig _ f E F

end Ree.LaurentTower
