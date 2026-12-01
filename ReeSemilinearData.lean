/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeChosenChartModels
import ReePureTransitionPacket

/-! A single compatible chart diagram for the original semilinear arrow
on the whole origin-and-critical family. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 1200
set_option Elab.async false
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ} (hn : 1 ≤ n)
variable {L k : Type} [Field L] [CharP L 3] [IsAlgClosed L] [Field k] [CharP k 3]
    [Algebra (firstField n) L]
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]
variable (constants : k →+* L) (tower : Extension n →+* L)
variable (ht : ∀ x : firstField n, tower (x : Extension n) = algebraMap (firstField n) L x)
variable (units : ∀ x : k, x ≠ 0 → v (constants x) = 1)
variable (red : GaussSectionReduction v constants units)
variable (σ : L ≃+* L) (η : Lˣ)

local notation "s" => tower (originalClusterS n)
local notation "sv" => originalChartPoleUnit v tower ht
local notation "A" => OriginalLocalFourierProductAlgebra n s
local notation "cs" => geometryCentres hn tower
local notation "rs" => geometryScales hn v constants tower ht
local notation "e" => originalReeChosenModels hn v constants tower ht
local notation "M" => fun i => canonicalChartModel v constants (cs i) (rs i) A
  (ReeChartResidue n k i) units red (e i)

def reeSemilinearChartAmbient (hσ : σ (tower (originalClusterS n)) = (η : L) * tower (originalClusterS n))
    (hη : η ^ (q n - 1) = 1) : A ≃+* A :=
  originalGeometryProductRingAction n σ sv η hσ hη

/-- Choose the exact affine transition once, for use both in the bounded
diagram and in the signed scalar analysis. -/
def originalReeSemilinearData
    (hv : ∀ x : L, v (σ x) = v x)
    (hσ : σ (tower (originalClusterS n)) = (η : L) * tower (originalClusterS n))
    (hη : η ^ (q n - 1) = 1) : ReeTransitionData n :=
  (originalReePureTransitionPacket hn v constants tower ht σ η hv hη hσ).choose

/-- The exact affine statements and their scalar increments for the same
chosen data used by the bounded chart transition. -/
def originalReeSemilinearData_spec
    (hv : ∀ x : L, v (σ x) = v x)
    (hσ : σ (tower (originalClusterS n)) = (η : L) * tower (originalClusterS n))
    (hη : η ^ (q n - 1) = 1) :=
  (originalReePureTransitionPacket hn v constants tower ht σ η hv hη hσ).choose_spec

end Ree.LaurentTower
