/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCriticalDiscPullback
import ReeCriticalGaugeTransport
import ReeGaussianResidueActions
import ReeProductRingExt

/-! Compatibility of the ambient semilinear map with the two normalized
Gaussian sheets, before reduction. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000

variable {L : Type} [Field L] [CharP L 3]
variable (v : Valuation L NNReal) (n : ℕ) (s : L)
local notation "G" => unitGaussCompletion v
local notation "φ" => polynomialUnitGaussEmbedding v
local notation "AFF" => OriginalLocalFourierProductAlgebra n s
local notation "B" => PrimeASAlgebra 3 (φ (X^2))

abbrev ReeCriticalGaussian {L : Type} [Field L] [CharP L 3] (v : Valuation L NNReal)
    (n : ℕ) (s c : L) (b : Lˣ) (z θ : L) :=
  let embed := polynomialUnitGaussEmbedding v
  letI : Algebra L[X] (unitGaussCompletion v) := (coordinate v c b).toAlgebra
  CriticalPureGaussianPackage (descentPhase n s) (C s * X) (embed (X^2))
    (embed (C z)) (embed (C θ)) (embed (C ((b : L) / c) * X)) (embed (quadraticChartPhase n s c b - X^2))

def reeCriticalGaussianRestrict {c : L} {b : Lˣ} {z θ : L}
    (p : ReeCriticalGaussian v n s c b z θ) : AFF →+* B × B := by
  letI : Algebra L[X] G := (coordinate v c b).toAlgebra
  let incl : AFF →ₐ[L[X]] G ⊗[L[X]] AFF := Algebra.TensorProduct.includeRight
  exact p.equiv.toRingHom.comp incl.toRingHom

theorem reeCriticalGaussianRestrict_base {c : L} {b : Lˣ} {z θ : L}
    (p : ReeCriticalGaussian v n s c b z θ) (w : L[X]) :
    reeCriticalGaussianRestrict v n s p (algebraMap L[X] AFF w) =
      algebraMap G (B × B) (coordinate v c b w) := by
  letI : Algebra L[X] G := (coordinate v c b).toAlgebra
  let incl : AFF →ₐ[L[X]] G ⊗[L[X]] AFF := Algebra.TensorProduct.includeRight
  change p.equiv (incl (algebraMap L[X] AFF w)) = _
  rw [incl.commutes, IsScalarTower.algebraMap_apply L[X] G (G ⊗[L[X]] AFF),
    p.equiv.commutes]
  rfl

def reeCriticalGaussianUnit {c : L} {b : Lˣ} {z θ : L}
    (p : ReeCriticalGaussian v n s c b z θ) : Gˣ :=
  letI : Algebra L[X] G := (coordinate v c b).toAlgebra
  p.unit

def reeCriticalGaussianGauge {c : L} {b : Lˣ} {z θ : L}
    (p : ReeCriticalGaussian v n s c b z θ) : G :=
  letI : Algebra L[X] G := (coordinate v c b).toAlgebra
  p.gauge

theorem reeCriticalGaussianRestrict_quadratic {c : L} {b : Lˣ} {z θ : L}
    (p : ReeCriticalGaussian v n s c b z θ) :
    let x := φ (C z) * (reeCriticalGaussianUnit v n s p : G)
    reeCriticalGaussianRestrict v n s p
      ((1 : LocalQuotientCurveAlgebra n s) ⊗ₜ[L[X]] quadraticKummerGenerator (C s * X)) =
        (algebraMap G B x, algebraMap G B (-x)) := by
  letI : Algebra L[X] G := (coordinate v c b).toAlgebra
  exact p.quadratic_image

theorem reeCriticalGaussianRestrict_cubic {c : L} {b : Lˣ} {z θ : L}
    (p : ReeCriticalGaussian v n s c b z θ) :
    let y := primeASGenerator 3 (φ (X^2)) + algebraMap G B (φ (C θ) + reeCriticalGaussianGauge v n s p)
    reeCriticalGaussianRestrict v n s p
      (localQuotientCurveY n s ⊗ₜ[L[X]] (1 : OriginalLocalFourierQuadraticAlgebra s)) = (y, y) := by
  letI : Algebra L[X] G := (coordinate v c b).toAlgebra
  exact p.cubic_image

private abbrev reeCriticalASCoordinate :=
  primeASGenerator 3 (φ (X^2))

variable (σ : L ≃+* L) (hv : ∀ x : L, v (σ x) = v x)
variable (coordinateSign sheetSign : Bool) (d : ZMod 3)
local notation "γ" => reeGaussSignedAction v σ hv coordinateSign

def criticalPureASAction : B ≃+* B := by
  letI : Nontrivial G := by
    refine nontrivial_of_ne (1 : G) 0 ?_
    intro h
    have h1 := unitGaussCoordinateNorm_one v
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  exact reeGaussianASAction _ γ (reeGaussSignedAction_square v σ hv coordinateSign) d

/-- On the generic Gaussian product, the sign of the normalized Kummer
root determines whether the two sheets exchange. -/
def reeCriticalPureAction : (B × B) ≃+* (B × B) :=
  let f := criticalPureASAction v σ hv coordinateSign d
  (f.prodCongr f).trans (if sheetSign then (RingEquiv.prodComm : _ ≃+* _) else RingEquiv.refl _)

theorem reeCriticalPureAction_apply (x y : B) :
    reeCriticalPureAction v σ hv coordinateSign sheetSign d (x, y) =
      if sheetSign then
        (criticalPureASAction v σ hv coordinateSign d y, criticalPureASAction v σ hv coordinateSign d x)
      else
        (criticalPureASAction v σ hv coordinateSign d x, criticalPureASAction v σ hv coordinateSign d y) := by
  cases sheetSign <;> rfl

theorem pureAS_base (x : G) :
    criticalPureASAction v σ hv coordinateSign d (algebraMap G B x) = algebraMap G B (γ x) := by
  unfold criticalPureASAction
  apply reeGaussianASAction_base

theorem pureAS_root :
    criticalPureASAction v σ hv coordinateSign d (reeCriticalASCoordinate v) =
      reeCriticalASCoordinate v + algebraMap G B (primeASConstant 3 d) := by
  unfold criticalPureASAction
  apply reeGaussianASAction_root

private theorem reeCriticalPureAction_base (x : G) :
    reeCriticalPureAction v σ hv coordinateSign sheetSign d (algebraMap G (B × B) x) =
      algebraMap G (B × B) (γ x) := by
  cases sheetSign <;> exact Prod.ext (pureAS_base v σ hv coordinateSign d x)
    (pureAS_base v σ hv coordinateSign d x)

variable (s₁ η : Lˣ)
variable (hσ : σ (s₁ : L) = ((η * s₁ : Lˣ) : L)) (hη : η ^ (q n - 1) = 1)
variable (c c' z z' θ θ' : L) (b b' : Lˣ)
local notation "s₀" => (s₁ : L)
local notation "A₁" => OriginalLocalFourierProductAlgebra n s₀
local notation "ξ" => (η ^ (a n * ((e n - 1) / 2)) : Lˣ)
local notation "act" => originalGeometryProductRingAction n σ s₁ η hσ hη

/-- The original semilinear map on the Fourier product agrees with
the exact signed and translated map on both normalized sheets. -/
theorem originalCriticalPureAmbientSquare
    (p : ReeCriticalGaussian v n s₀ c b z θ)
    (p' : ReeCriticalGaussian v n s₀ c' b' z' θ')
    (hcoordinate : (γ).toRingHom.comp (coordinate v c b) =
      (coordinate v c' b').comp (reeInputLineAction n σ η).toRingHom)
    (hunit : γ (reeCriticalGaussianUnit v n s₀ p : G) = (reeCriticalGaussianUnit v n s₀ p' : G))
    (hgauge : γ (reeCriticalGaussianGauge v n s₀ p) = (reeCriticalGaussianGauge v n s₀ p'))
    (hsheet : σ z = if sheetSign then -((ξ : L) * z') else (ξ : L) * z')
    (hshift : θ' - σ θ = primeASConstant 3 (A := L) d) :
    (reeCriticalPureAction v σ hv coordinateSign sheetSign d).toRingHom.comp
      (reeCriticalGaussianRestrict v n s₀ p) =
      (reeCriticalGaussianRestrict v n s₀ p').comp (act).toRingHom := by
  let R := reeCriticalGaussianRestrict v n s₀ p
  let R' := reeCriticalGaussianRestrict v n s₀ p'
  let T := reeCriticalPureAction v σ hv coordinateSign sheetSign d
  apply originalReeProductRingHom_ext n s₀
  · apply RingHom.ext
    intro w
    change T (R (algebraMap L[X] A₁ w)) = R' (act (algebraMap L[X] A₁ w))
    have hc := RingHom.congr_fun hcoordinate w
    have hw : act (algebraMap L[X] A₁ w) =
        algebraMap L[X] A₁ (reeInputLineAction n σ η w) :=
      RingHom.congr_fun (reeProductSemilinearInput n σ s₁ η hσ hη) w
    rw [hw]
    change T (reeCriticalGaussianRestrict v n s₀ p (algebraMap L[X] A₁ w)) =
      reeCriticalGaussianRestrict v n s₀ p' (algebraMap L[X] A₁ (reeInputLineAction n σ η w))
    rw [reeCriticalGaussianRestrict_base, reeCriticalGaussianRestrict_base]
    exact (reeCriticalPureAction_base v σ hv coordinateSign sheetSign d _).trans
      (congrArg (algebraMap G (B × B)) hc)
  · let X₀ := (1 : LocalQuotientCurveAlgebra n s₀) ⊗ₜ[L[X]] quadraticKummerGenerator (C s₀ * X)
    change T (R X₀) = R' (act X₀)
    have hX : act X₀ = algebraMap L[X] A₁ (C (ξ : L)) * X₀ :=
      originalGeometryProductRingAction_quadraticRoot n σ s₁ η hσ hη
    have hpX : R X₀ = (algebraMap G B (φ (C z) * (reeCriticalGaussianUnit v n s₀ p : G)),
        algebraMap G B (-(φ (C z) * (reeCriticalGaussianUnit v n s₀ p : G)))) := reeCriticalGaussianRestrict_quadratic v n s₀ p
    have hqX : R' X₀ = (algebraMap G B (φ (C z') * (reeCriticalGaussianUnit v n s₀ p' : G)),
        algebraMap G B (-(φ (C z') * (reeCriticalGaussianUnit v n s₀ p' : G)))) := reeCriticalGaussianRestrict_quadratic v n s₀ p'
    rw [hX, map_mul, hpX, hqX]
    have hbase : R' (algebraMap L[X] A₁ (C (ξ : L))) = algebraMap G (B × B) (φ (C (ξ : L))) := by
      rw [reeCriticalGaussianRestrict_base]
      change algebraMap G (B × B) (φ ((C (ξ : L)).comp (C c' + C (b' : L) * X))) = _
      rw [C_comp]
    rw [hbase]
    let u := (reeCriticalGaussianUnit v n s₀ p : G)
    let u' := (reeCriticalGaussianUnit v n s₀ p' : G)
    let x := φ (C z) * u
    let y := φ (C z') * u'
    let t := φ (C (ξ : L))
    change T (algebraMap G B x, algebraMap G B (-x)) =
      (algebraMap G B t * algebraMap G B y, algebraMap G B t * algebraMap G B (-y))
    have hγ : γ x = if sheetSign then -(t*y) else t*y := by
      change γ (φ (C z) * u) = _
      rw [map_mul, reeGaussSignedAction_constant, hunit, hsheet]
      cases sheetSign <;> simp [t, y, u', ← Polynomial.C_mul, mul_assoc]
    dsimp only [T]
    rw [reeCriticalPureAction_apply]
    cases sheetSign <;>
      simp only [Bool.false_eq_true, ↓reduceIte, pureAS_base, map_neg, hγ, map_mul, mul_neg, neg_neg]
  · let Y := localQuotientCurveY n s₀ ⊗ₜ[L[X]] (1 : OriginalLocalFourierQuadraticAlgebra s₀)
    change T (R Y) = R' (act Y)
    have hY : act Y = Y := originalGeometryProductRingAction_cubicRoot n σ s₁ η hσ hη
    have hx : R Y =
        (reeCriticalASCoordinate v + algebraMap G B (φ (C θ) + (reeCriticalGaussianGauge v n s₀ p)),
          reeCriticalASCoordinate v + algebraMap G B (φ (C θ) + (reeCriticalGaussianGauge v n s₀ p))) := reeCriticalGaussianRestrict_cubic v n s₀ p
    have hy : R' Y =
        (reeCriticalASCoordinate v + algebraMap G B (φ (C θ') + (reeCriticalGaussianGauge v n s₀ p')),
          reeCriticalASCoordinate v + algebraMap G B (φ (C θ') + (reeCriticalGaussianGauge v n s₀ p'))) := reeCriticalGaussianRestrict_cubic v n s₀ p'
    rw [hY, hx, hy]
    have hc : primeASConstant 3 (A := G) d = φ (C θ') - φ (C (σ θ)) := by
      let f := (φ).comp (Polynomial.C : L →+* L[X])
      change _ = f θ' - f (σ θ)
      rw [← map_sub, hshift, ← ZMod.natCast_zmod_val d]
      exact (map_natCast f _).symm
    have hpoint :
        criticalPureASAction v σ hv coordinateSign d
          (reeCriticalASCoordinate v + algebraMap G B (φ (C θ) + (reeCriticalGaussianGauge v n s₀ p))) =
        reeCriticalASCoordinate v + algebraMap G B (φ (C θ') + (reeCriticalGaussianGauge v n s₀ p')) := by
      rw [map_add, pureAS_root, pureAS_base, map_add γ, reeGaussSignedAction_constant, hgauge,
        add_assoc, ← map_add, hc]
      congr 2
      ring
    cases sheetSign <;> exact Prod.ext hpoint hpoint

end Ree.LaurentTower
