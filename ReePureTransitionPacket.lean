/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeTransitionData
import ReeExactCriticalTransitions
import ReeOriginAmbientSquare

/-! The exact affine action packet for one original Ree semilinear
substitution, before passage to power-bounded charts. -/
noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {n : ℕ} (hn : 1 ≤ n)
variable {L k : Type} [Field L] [CharP L 3] [IsAlgClosed L] [Field k] [CharP k 3]
    [Algebra (firstField n) L]
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]
variable (constants : k →+* L) (tower : Extension n →+* L)
variable (ht : ∀ x : firstField n, tower (x : Extension n) = algebraMap (firstField n) L x)

local notation "s" => tower (originalClusterS n)
local notation "c" => embeddedCriticalCentre hn tower
local notation "b" => geometryCriticalScales hn v constants tower ht
local notation "z" => originalEmbeddedCriticalKummer hn v constants tower ht
local notation "θ" => fun i => tower (originalEmbeddedCriticalOrdinate hn tower i)

def reeExactPoleUnit : Lˣ :=
  Units.mk0 s (by
    intro hz
    have h := geometryChart_pole_value v tower ht
    rw [hz, map_zero] at h
    exact (not_lt_of_ge zero_le_one) h)

local notation "sv" => reeExactPoleUnit v tower ht
variable (σ : L ≃+* L) (η : Lˣ) (hv : ∀ x : L, v (σ x) = v x)
variable (hη : η ^ (q n - 1) = 1)

local notation "ambient" => originalGeometryProductRingAction n σ sv η
local notation "O" => originalOriginPureRestrict v n sv (geometryChart_pole_value v tower ht)
local notation "R" => fun i => reeCriticalGaussianRestrict v n s
  (originalExactCriticalGaussian hn v constants tower ht i)

/-- The one origin and all critical pairs move according to the same
affine arrow. The packet records the origin sign and the scalar
increment on each critical pair. -/
theorem originalReePureTransitionPacket
    (hσ : σ (tower (originalClusterS n)) = (η : L) * tower (originalClusterS n)) :
    ∃ data : ReeTransitionData n,
      (η ^ ((q n - 1) / 2) : Lˣ).val = (if data.originSign then -1 else 1) ∧
      data.originShift = 0 ∧
      (reeOriginPureAction v σ hv data.originSign data.originShift).toRingHom.comp O =
        (O).comp (ambient hσ hη).toRingHom ∧
      ∀ i : ReeCriticalLabel n,
        c i = (η : L) ^ a n * σ (c (data.criticalPerm i)) ∧
        (b i : L) = (η : L) ^ a n *
          ((if data.transverseSign i then (-1 : L) else 1) * σ (b (data.criticalPerm i) : L)) ∧
        (σ (z (data.criticalPerm i)) =
          if data.sheetSign i then -((η ^ (a n * ((e n - 1) / 2)) : Lˣ).val * z i)
          else (η ^ (a n * ((e n - 1) / 2)) : Lˣ).val * z i) ∧
        (θ) i - σ ((θ) (data.criticalPerm i)) =
          primeASConstant 3 (A := L) (data.cubicShift i) ∧
        (reeCriticalPureAction v σ hv (data.transverseSign i)
          (data.sheetSign i) (data.cubicShift i)).toRingHom.comp (R (data.criticalPerm i)) =
          (R i).comp (ambient hσ hη).toRingHom := by
  obtain ⟨π, hπ⟩ := originalCriticalCentrePermutation hn tower sv η σ rfl hσ hη
  have centre (i : ReeCriticalLabel n) : c i = (η : L) ^ a n * σ (c (π.symm i)) := by
    simpa only [Equiv.apply_symm_apply] using hπ (π.symm i)
  have trans (i : ReeCriticalLabel n) :=
    originalExactCriticalGaussian_transition hn v constants tower ht σ sv η rfl hσ hη hv
      (π.symm i) i (centre i)
  choose transverse sheet cubic scaled rooted translated square using trans
  obtain ⟨originSign, originValue, originSquare⟩ := originalOriginPureAmbientSquare v n sv
    (geometryChart_pole_value v tower ht) σ η hv hσ hη
  exact ⟨⟨π.symm, transverse, sheet, cubic, originSign, 0⟩, originValue, rfl, originSquare,
    fun i => ⟨centre i, scaled i, rooted i, translated i, square i⟩⟩

end Ree.LaurentTower
