/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeExactCriticalGauge
import ReeCriticalAmbientSquare

/-! The normalized ambient transition on the critical pair model in the
original common geometric field. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

variable {n : ℕ} (hn : 1 ≤ n)
variable {L k : Type} [Field L] [CharP L 3] [IsAlgClosed L] [Field k] [CharP k 3]
    [Algebra (firstField n) L]
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]
variable (constants : k →+* L) (tower : Extension n →+* L)
variable (ht : ∀ x : firstField n, tower (x : Extension n) = algebraMap (firstField n) L x)

local notation "s" => tower (originalClusterS n)
local notation "b" => geometryCriticalScales hn v constants tower ht
local notation "c" => embeddedCriticalCentre hn tower
local notation "z" => originalEmbeddedCriticalKummer hn v constants tower ht
local notation "θ" => fun i => tower (originalEmbeddedCriticalOrdinate hn tower i)
local notation "G" => unitGaussCompletion v

/-- A chosen chart with both roots and the full scalar in its original
Laurent tower. -/
def originalExactCriticalGaussian (i : ReeCriticalLabel n) :
    ReeCriticalGaussian v n s (c i) (b i) (z i) ((θ) i) := by
  have hcs : v (c i) = 1 := by
    change v (tower (originalExactCriticalCenter hn i.1 i.2 : Extension n)) = 1
    rw [ht]
    exact (Valuation.HasExtension.val_map_eq_one_iff (firstCoordinateValuation n) v _).mpr
      (originalExactCriticalCenter_value hn i.1 i.2)
  exact criticalPureGaussianPackage v hn s (c i) (b i)
    (geometryChart_pole_value v tower ht) hcs
    ((embeddedCriticalCentre_roots hn tower s rfl _).mpr ⟨i, rfl⟩)
    (geometryCriticalScale_normalized hn v constants tower ht i)
    (z i) (originalEmbeddedCriticalKummer_square hn v constants tower ht i)
    ((θ) i) (originalEmbeddedCriticalOrdinate_equation hn tower i)

private theorem embeddedCubicDifference {F : Type} [Field F] [CharP F 3]
    (x y : F) (hxy : x - y = 0 ∨ x - y = 1 ∨ x - y = -1) :
    ∃ d : ZMod 3, y - x = primeASConstant 3 (A := F) d := by
  rw [← neg_sub x y]
  rcases hxy with h | h | h
  · exact ⟨0, by rw [h, neg_zero, map_zero]⟩
  · exact ⟨-1, by rw [h, map_neg, map_one]⟩
  · exact ⟨1, by rw [h, neg_neg, map_one]⟩

variable (σ : L ≃+* L) (sv η : Lˣ) (hs : (sv : L) = tower (originalClusterS n))
variable (hσ : σ (sv : L) = ((η * sv : Lˣ) : L)) (hη : η ^ (q n - 1) = 1)
variable (hv : ∀ x : L, v (σ x) = v x)

private def exactCriticalGaussianForUnit (i : ReeCriticalLabel n) :
    ReeCriticalGaussian v n (sv : L) (c i) (b i) (z i) ((θ) i) :=
  hs.symm ▸ originalExactCriticalGaussian hn v constants tower ht i

/-- Use the given signs and cubic translation to identify the two
normalized chart restrictions. -/
theorem originalExactCriticalGaussian_transition_ofSigns
    (i j : ReeCriticalLabel n) (transverse sheet : Bool) (d : ZMod 3)
    (hc : c j = (η : L)^a n * σ (c i))
    (hb : (b j : L) = (η : L)^a n * ((if transverse then (-1 : L) else 1) * σ (b i : L)))
    (hz : σ (z i) = if sheet then -((η ^ (a n * ((e n - 1) / 2)) : Lˣ).val * z j)
      else (η ^ (a n * ((e n - 1) / 2)) : Lˣ).val * z j)
    (hd : (θ) j - σ ((θ) i) = primeASConstant 3 (A := L) d) :
    (reeCriticalPureAction v σ hv transverse sheet d).toRingHom.comp
      (reeCriticalGaussianRestrict v n (sv : L) (exactCriticalGaussianForUnit hn v constants tower ht sv hs i)) =
      (reeCriticalGaussianRestrict v n (sv : L) (exactCriticalGaussianForUnit hn v constants tower ht sv hs j)).comp
        (originalGeometryProductRingAction n σ sv η hσ hη).toRingHom := by
  let p := exactCriticalGaussianForUnit hn v constants tower ht sv hs i
  let p' := exactCriticalGaussianForUnit hn v constants tower ht sv hs j
  apply originalCriticalPureAmbientSquare v n σ hv transverse sheet d sv η hσ hη
    (c i) (c j) (z i) (z j) ((θ) i) ((θ) j) (b i) (b j) p p'
  · apply RingHom.ext
    intro w
    change reeGaussSignedAction v σ hv transverse (polynomialUnitGaussEmbedding v
      (w.comp (C (c i) + C (b i : L) * X))) =
      polynomialUnitGaussEmbedding v ((reeInputLineAction n σ η w).comp (C (c j) + C (b j : L) * X))
    rw [reeGaussSignedAction_embedding]
    exact congrArg (polynomialUnitGaussEmbedding v) (RingHom.congr_fun
      (originalCriticalTransitionCoordinate n σ η transverse _ _ _ _ hc hb) w)
  · have U := originalCriticalTransitionUnit v n σ η hv transverse _ _ _ _ hc hb
    letI : Algebra L[X] G := (coordinate v (c i) (b i)).toAlgebra
    have hi := p.unit_strict
    have hie := p.unit_equation
    letI : Algebra L[X] G := (coordinate v (c j) (b j)).toAlgebra
    exact U _ _ hi p'.unit_strict hie p'.unit_equation
  · have Q := originalCriticalTransitionGauge v n σ sv η hσ hη hv transverse _ _ _ _ hc hb
    letI : Algebra L[X] G := (coordinate v (c i) (b i)).toAlgebra
    have hi := p.gauge_strict
    have hie := p.gauge_equation
    letI : Algebra L[X] G := (coordinate v (c j) (b j)).toAlgebra
    exact Q _ _ hi p'.gauge_strict hie p'.gauge_equation
  · exact hz
  · exact hd

/-- For any two labels matched by the verified critical-centre permutation,
the original semilinear map carries their normalized sheets by the
specified sign and a cubic deck translation. -/
theorem originalExactCriticalGaussian_transition (i j : ReeCriticalLabel n)
    (hc : c j = (η : L)^a n * σ (c i)) :
    ∃ transverse sheet : Bool, ∃ d : ZMod 3,
      (b j : L) = (η : L)^a n * ((if transverse then (-1 : L) else 1) * σ (b i : L)) ∧
      (σ (z i) = if sheet then -((η ^ (a n * ((e n - 1) / 2)) : Lˣ).val * z j)
        else (η ^ (a n * ((e n - 1) / 2)) : Lˣ).val * z j) ∧
      (θ) j - σ ((θ) i) = primeASConstant 3 (A := L) d ∧
      let p := exactCriticalGaussianForUnit hn v constants tower ht sv hs i
      let p' := exactCriticalGaussianForUnit hn v constants tower ht sv hs j
      (reeCriticalPureAction v σ hv transverse sheet d).toRingHom.comp
        (reeCriticalGaussianRestrict v n (sv : L) p) =
        (reeCriticalGaussianRestrict v n (sv : L) p').comp
          (originalGeometryProductRingAction n σ sv η hσ hη).toRingHom := by
  have hi : (sv : L)^(3*h n+2) * (c i)^(m n-2) * (b i : L)^2 = -1 :=
    hs.symm ▸ geometryCriticalScale_normalized hn v constants tower ht i
  have hj : (sv : L)^(3*h n+2) * (c j)^(m n-2) * (b j : L)^2 = -1 :=
    hs.symm ▸ geometryCriticalScale_normalized hn v constants tower ht j
  have hzi : (z i)^2 = (sv : L) * c i :=
    hs.symm ▸ originalEmbeddedCriticalKummer_square hn v constants tower ht i
  have hzj : (z j)^2 = (sv : L) * c j :=
    hs.symm ▸ originalEmbeddedCriticalKummer_square hn v constants tower ht j
  have hθi : ((θ) i)^3 - (θ) i = (descentPhase n (sv : L)).eval (c i) :=
    hs.symm ▸ originalEmbeddedCriticalOrdinate_equation hn tower i
  have hθj : ((θ) j)^3 - (θ) j = (descentPhase n (sv : L)).eval (c j) :=
    hs.symm ▸ originalEmbeddedCriticalOrdinate_equation hn tower j
  obtain ⟨d, hd⟩ := embeddedCubicDifference (σ ((θ) i)) ((θ) j)
    (originalCriticalTransitionCubicShift n σ sv η hσ hη _ _ _ _ hc hθi hθj)
  obtain ⟨sheet, hz⟩ : ∃ sheet : Bool,
      σ (z i) = if sheet then -((η ^ (a n * ((e n - 1) / 2)) : Lˣ).val * z j)
        else (η ^ (a n * ((e n - 1) / 2)) : Lˣ).val * z j := by
    rcases originalCriticalTransitionSheet n σ sv η hσ hη _ _ _ _ hc hzi hzj with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨transverse, hb⟩ : ∃ transverse : Bool,
      (b j : L) = (η : L)^a n * ((if transverse then (-1 : L) else 1) * σ (b i : L)) := by
    rcases originalCriticalTransitionScale n σ sv η hσ hη _ _ _ _ hc hi hj with h | h
    · exact ⟨false, by simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using h⟩
    · exact ⟨true, by simpa only [↓reduceIte, neg_one_mul, mul_neg] using h⟩
  refine ⟨transverse, sheet, d, hb, hz, hd, ?_⟩
  exact originalExactCriticalGaussian_transition_ofSigns hn v constants tower ht σ sv η hs hσ hη hv
    i j transverse sheet d hc hb hz hd

include hs in
/-- Over the original splitting tower, the two signs agree and the cubic
translation vanishes on each critical pair. -/
theorem originalExactCriticalGaussian_kernel (i : ReeCriticalLabel n)
    (fix : ∀ x : Extension n, σ (tower x) = tower x) :
    let sfix : σ (sv : L) = (((1 : Lˣ) * sv : Lˣ) : L) := by rw [one_mul, hs, fix]
    ∃ sign : Bool,
      let R := reeCriticalGaussianRestrict v n (sv : L)
        (exactCriticalGaussianForUnit hn v constants tower ht sv hs i)
      (reeCriticalPureAction v σ hv sign sign 0).toRingHom.comp R =
        R.comp (originalGeometryProductRingAction n σ sv 1 sfix (one_pow _)).toRingHom := by
  dsimp only
  have hsfix : σ (sv : L) = (((1 : Lˣ) * sv : Lˣ) : L) := by rw [one_mul, hs, fix]
  have hc : c i = ((1 : Lˣ) : L)^a n * σ (c i) := by
    rw [Units.val_one, one_pow, one_mul]
    exact (fix _).symm
  have hd : (θ) i - σ ((θ) i) = primeASConstant 3 (A := L) 0 := by
    change tower (originalEmbeddedCriticalOrdinate hn tower i) -
      σ (tower (originalEmbeddedCriticalOrdinate hn tower i)) = _
    rw [fix, sub_self, map_zero]
  rcases originalEmbeddedCriticalKernelSignMatch hn v constants tower ht i σ fix with ⟨hb, hz⟩ | ⟨hb, hz⟩
  · refine ⟨false, originalExactCriticalGaussian_transition_ofSigns hn v constants tower ht σ sv 1
      hs hsfix (one_pow _) hv i i false false 0 hc ?_ ?_ hd⟩
    · simpa only [Units.val_one, one_pow, Bool.false_eq_true, ↓reduceIte, one_mul] using hb.symm
    · simpa only [one_pow, Units.val_one, Bool.false_eq_true, ↓reduceIte, one_mul] using hz
  · refine ⟨true, originalExactCriticalGaussian_transition_ofSigns hn v constants tower ht σ sv 1
      hs hsfix (one_pow _) hv i i true true 0 hc ?_ ?_ hd⟩
    · simp only [Units.val_one, one_pow, ↓reduceIte, one_mul, neg_one_mul, hb, neg_neg]
    · simpa only [one_pow, Units.val_one, ↓reduceIte, one_mul] using hz

end Ree.LaurentTower
