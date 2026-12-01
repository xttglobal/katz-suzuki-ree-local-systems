/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartValuedDisc
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.TensorProduct.Finite

/-! Every valued-field point above a closed disc lifts uniquely to its
finite Gauss pullback. The lift is bounded on the canonical integral
model. The target valuation may have arbitrary rank. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Polynomial Ladic
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 480000
set_option quotPrecheck false

variable {L E Δ : Type} [Field L] [Field E] [LinearOrderedCommGroupWithZero Δ]
  [Valued E Δ] [CompleteSpace E] (v : Valuation L NNReal) (u : L →+* E)
local notation "w" => (Valued.v : Valuation E Δ)
variable (order : ∀ a b : L, v a ≤ v b → (Valued.v : Valuation E Δ) (u a) ≤ (Valued.v : Valuation E Δ) (u b))
  (cont : Continuous (fun a : WithAbs (valuationRealAbsoluteValue v) => u a.ofAbs))
  (c : L) (r : Lˣ) (x : E)

theorem valuedDiscParameter_bound :
    w ((x-u c)/u (r : L)) ≤ 1 ↔ w (x-u c) ≤ w (u (r : L)) := by
  rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero (w)).mpr (r.isUnit.map u).ne_zero))]

variable (bound : (Valued.v : Valuation E Δ) (x-u c) ≤ (Valued.v : Valuation E Δ) (u (r : L)))
local notation "z" => ((x-u c)/u (r : L))
local notation "hz" => (valuedDiscParameter_bound u c r x).mpr bound
local notation "ev" => valuedGaussDiscEvaluation v u order cont z hz

theorem valuedDisc_over_abscissa : (ev).comp (coordinate v c r) = eval₂RingHom u x := by
  apply Polynomial.ringHom_ext
  · intro a
    change ev (coordinate v c r (C a)) = _
    rw [show coordinate v c r (C a) = polynomialUnitGaussEmbedding v (C a) by simp [coordinate]]
    rw [valuedGaussDiscEvaluation_polynomial]
    simp
  · change ev (polynomialUnitGaussEmbedding v (aeval _ X)) = _
    rw [aeval_X, valuedGaussDiscEvaluation_polynomial]
    simp only [coe_eval₂RingHom, eval₂_add, eval₂_C, eval₂_mul, eval₂_X]
    field_simp [(r.isUnit.map u).ne_zero]
    <;> ring

def valuedFinitePullbackPoints (A : Type) [CommRing A] [Algebra L[X] A] :
    letI : Algebra L[X] E := (eval₂RingHom u x).toAlgebra
    letI : Algebra L[X] (unitGaussCompletion v) := (coordinate v c r).toAlgebra
    letI : Algebra (unitGaussCompletion v) E := (ev).toAlgebra
    (A →ₐ[L[X]] E) ≃ (finitePullback v c r A →ₐ[unitGaussCompletion v] E) := by
  letI : Algebra L[X] E := (eval₂RingHom u x).toAlgebra
  letI : Algebra L[X] (unitGaussCompletion v) := (coordinate v c r).toAlgebra
  letI : Algebra (unitGaussCompletion v) E := (ev).toAlgebra
  letI : SMul L[X] (unitGaussCompletion v) := Algebra.toSMul
  letI : IsScalarTower L[X] (unitGaussCompletion v) E :=
    IsScalarTower.of_algebraMap_eq' (valuedDisc_over_abscissa v u order cont c r x bound).symm
  exact AlgHom.liftEquiv L[X] (unitGaussCompletion v) A E

theorem valuedFinitePoint_bounded {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] (f : B →+* E) (h : ∀ a : R, w (f (algebraMap R B a)) ≤ 1) (b : B) :
    w (f b) ≤ 1 := by
  let base : R →+* (w).integer := (f.comp (algebraMap R B)).codRestrict _ h
  exact ((Valuation.integer.integers (w)).isIntegral_iff_v_le_one).mp
    (IsIntegral.map_of_comp_eq base f (RingHom.ext fun _ => rfl) (Algebra.IsIntegral.isIntegral b))

private theorem finiteTensor_bounded {R O T D U : Type} [CommRing R] [CommRing O] [CommRing T]
    [CommRing D] [CommRing U] [Algebra R O] [Algebra R T] [Algebra R D] [Module.Finite R D]
    [Algebra T U] [Algebra T E] (i : O →ₐ[R] T) (e : U ≃ₐ[T] (T ⊗[R] D)) (p : U →ₐ[T] E)
    (base : ∀ a : O, w (algebraMap T E (i a)) ≤ 1) (b : O ⊗[R] D) :
    w (p (e.symm (Algebra.TensorProduct.map (S := R) i (AlgHom.id R D) b))) ≤ 1 := by
  let g := (p.toRingHom.comp e.symm.toRingHom).comp (Algebra.TensorProduct.map (S := R) i (AlgHom.id R D)).toRingHom
  apply valuedFinitePoint_bounded (R := O) g _ b
  intro a
  change w (p (e.symm (i a ⊗ₜ[R] (1 : D)))) ≤ 1
  exact (congrArg (fun t : E => w t ≤ 1)
    ((congrArg p (e.symm.commutes (i a))).trans (p.commutes (i a)))).mpr (base a)

variable {k : Type} [Field k] (constants : k →+* L) (A D : Type) [CommRing A] [Algebra L[X] A]
  [CommRing D] [Algebra k[X] D] [Module.Finite k[X] D] (unit : ∀ a : k, a ≠ 0 → v (constants a) = 1)
  (red : GaussSectionReduction v constants unit) (model : ChartModelEquiv v constants c r A D)

theorem valuedFinitePullback_integral
    (point : letI : Algebra L[X] (unitGaussCompletion v) := (coordinate v c r).toAlgebra
      letI : Algebra (unitGaussCompletion v) E := (ev).toAlgebra
      finitePullback v c r A →ₐ[unitGaussCompletion v] E)
    (b : boundedConstantPullback v constants unit D) :
    w (point ((canonicalChartModel v constants c r A D unit red model).generic b)) ≤ 1 := by
  letI : Algebra L[X] (unitGaussCompletion v) := (coordinate v c r).toAlgebra
  letI : Algebra (unitGaussCompletion v) E := (ev).toAlgebra
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v constants unit).toAlgebra
  letI : Algebra k[X] (unitGaussCompletion v) :=
    ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom constants)).toAlgebra
  let i : integralGauss v →ₐ[k[X]] unitGaussCompletion v := {
    toRingHom := (integralGauss v).subtype
    commutes' := fun _ => rfl }
  exact finiteTensor_bounded (R := k[X]) (O := integralGauss v) (T := unitGaussCompletion v)
    (D := D) (U := finitePullback v c r A) i model point
    (fun a => valuedGaussDiscEvaluation_integral v u order cont z hz a.val a.property) b

end Katz.GaussChartSpecialization
