/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeChartFactory

/-! # An affine chart ring on a canonical chart model, from generator data

Setting of `ReeChartFactory` (abstract `A`, `D`, canonical chart model with chosen `model`).
Given `φA : O[Z][W]/(W³ − W − F) → A`, residue elements `dZ, dW : D` and a small Gauss
scalar `gauge` with

* `hC`: `restrict ∘ φA` is `chartConstant` on the constants,
* `hZ`: `model (restrict (φA Z)) = 1 ⊗ dZ`,
* `hW`: `model (restrict (φA W)) = 1 ⊗ dW + gauge ⊗ 1`,

the lift `affineChartRing : O[Z][W]/(W³ − W − F) → B` (`Z ↦ 1 ⊗ dZ`, `W ↦ 1 ⊗ dW + gauge ⊗ 1`)
satisfies `generic ∘ affineChartRing = restrict ∘ φA` (`affineChartRing_generic`), and for any
`ρ` with the same constants, `Z ↦ dZ`, `W ↦ dW`, `reduce ∘ affineChartRing = ρ`
(`affineChartRing_reduce`).
-/
noncomputable section
namespace Katz.ComponentModel.OriginAffine
open Polynomial Ladic Katz.GaussChartSpecialization Katz.ComponentModel
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

section Chart
variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
    {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] [IsReduced D]
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)

local notation "Bc" => boundedConstantPullback v c unit D
local notation "Tc" => finitePullback v a r A
local notation "Gs" => unitGaussCompletion v
local notation "g" => (canonicalChartModel v c a r A D unit red model).generic
local notation "q" => (canonicalChartModel v c a r A D unit red model).reduce
local notation "rs" => (canonicalChartModel v c a r A D unit red model).restrict
local notation "O" => v.valuationSubring

/-- `d ↦ 1 ⊗ d : D → B`. -/
def bR : D →+* Bc := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  exact Algebra.TensorProduct.includeRight.toRingHom

/-- `d ↦ 1 ⊗ d : D → G ⊗ D`. -/
def cR : D →+* constantPullback v c D := by
  letI : Algebra k[X] Gs := ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom c)).toAlgebra
  exact Algebra.TensorProduct.includeRight.toRingHom

theorem generic_bR (d : D) :
    g (bR (v := v) (c := c) (unit := unit) d) = model.symm (cR (v := v) (c := c) d) := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  letI : Algebra k[X] Gs := ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom c)).toAlgebra
  let inclusion : integralGauss v →ₐ[k[X]] Gs :=
    { toRingHom := (integralGauss v).subtype, commutes' := fun _ => rfl }
  change model.symm (Algebra.TensorProduct.map inclusion (AlgHom.id k[X] D)
    ((1 : integralGauss v) ⊗ₜ[k[X]] d)) = _
  exact congrArg model.symm (Algebra.TensorProduct.map_tmul inclusion (AlgHom.id k[X] D) 1 d)

theorem reduce_bR (d : D) : q (bR (v := v) (c := c) (unit := unit) d) = d := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  let rd : integralGauss v →ₐ[k[X]] k[X] :=
    { toRingHom := red.reduce, commutes' := fun p => RingHom.congr_fun red.fixesSection p }
  change Algebra.TensorProduct.lid k[X] D (Algebra.TensorProduct.map rd (AlgHom.id k[X] D)
    ((1 : integralGauss v) ⊗ₜ[k[X]] d)) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, Algebra.TensorProduct.lid_tmul,
    one_smul]

variable [Fact (Nat.Prime 3)] {F : O[X]} (φA : asAffineRing O 3 F →+* A) (dZ dW : D)
  (gauge : integralGauss v) (hgauge : ‖(gauge : Gs)‖ < 1)
  (hC : ∀ o : O, rs (φA (algebraMap O[X] (asAffineRing O 3 F) (C o))) =
    chartConstant (v := v) (a := a) (r := r) (A := A) o)
  (hZ : model (rs (φA (algebraMap O[X] (asAffineRing O 3 F) X))) = cR (v := v) (c := c) dZ)
  (hW : model (rs (φA (primeASGenerator 3 F))) =
    cR (v := v) (c := c) dW + algebraMap Gs (constantPullback v c D) (gauge : Gs))

/-- `W_B = 1 ⊗ dW + gauge ⊗ 1`. -/
def affineW : Bc :=
  bR (v := v) (c := c) (unit := unit) dW + reeBoundedScalar (c := c) (unit := unit) (D := D) gauge

include hZ in
theorem affine_restrict_Z :
    rs (φA (algebraMap O[X] (asAffineRing O 3 F) X)) = g (bR (v := v) (c := c) (unit := unit) dZ) := by
  rw [generic_bR red model, AlgEquiv.eq_symm_apply]
  exact hZ

include hW in
theorem affine_restrict_W :
    rs (φA (primeASGenerator 3 F)) = g (affineW (unit := unit) dW gauge) := by
  rw [affineW, RingHom.map_add, generic_bR red model, generic_boundedScalar red model,
    ← AlgEquiv.commutes model.symm, ← map_add, AlgEquiv.eq_symm_apply]
  exact hW

include hC hZ hW in
theorem affine_relation :
    affineW (unit := unit) dW gauge ^ 3 - affineW (unit := unit) dW gauge =
      Polynomial.eval₂ (boundedConstant (c := c) (unit := unit) (D := D))
        (bR (v := v) (c := c) (unit := unit) dZ) F := by
  apply canonicalGeneric_injective' red model
  have hc : (g).comp (boundedConstant (c := c) (unit := unit) (D := D)) =
      ((rs).comp φA).comp ((algebraMap O[X] (asAffineRing O 3 F)).comp C) := by
    rw [generic_boundedConstant red model]
    apply RingHom.ext
    intro o
    exact (hC o).symm
  have key : algebraMap O[X] (asAffineRing O 3 F) F =
      Polynomial.eval₂ ((algebraMap O[X] (asAffineRing O 3 F)).comp C)
        (algebraMap O[X] (asAffineRing O 3 F) X) F := by
    rw [← Polynomial.hom_eval₂, Polynomial.eval₂_C_X]
  rw [RingHom.map_sub, RingHom.map_pow, Polynomial.hom_eval₂, hc,
    ← affine_restrict_W red model φA dW gauge hW, ← affine_restrict_Z red model φA dZ hZ]
  change ((rs).comp φA) (primeASGenerator 3 F) ^ 3 - ((rs).comp φA) (primeASGenerator 3 F) =
    Polynomial.eval₂ (((rs).comp φA).comp ((algebraMap O[X] (asAffineRing O 3 F)).comp C))
      (((rs).comp φA) (algebraMap O[X] (asAffineRing O 3 F) X)) F
  rw [← Polynomial.hom_eval₂, ← key, ← RingHom.map_pow, ← RingHom.map_sub, primeASGenerator_equation]

/-- **The affine chart ring** `O[Z][W]/(W³ − W − F) → B`. -/
def affineChartRing : asAffineRing O 3 F →+* Bc :=
  asAffineLift (boundedConstant (c := c) (unit := unit) (D := D))
    (bR (v := v) (c := c) (unit := unit) dZ) (affineW (unit := unit) dW gauge)
    (affine_relation red model φA dZ dW gauge hC hZ hW)

theorem affineChartRing_generic :
    (g).comp (affineChartRing red model φA dZ dW gauge hC hZ hW) = (rs).comp φA := by
  apply asAdjoinRoot_ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro o
      change g (affineChartRing red model φA dZ dW gauge hC hZ hW
        (algebraMap O[X] (asAffineRing O 3 F) (C o))) =
          rs (φA (algebraMap O[X] (asAffineRing O 3 F) (C o)))
      rw [affineChartRing, ← RingHom.comp_apply (asAffineLift _ _ _ _), asAffineLift_base,
        coe_eval₂RingHom, eval₂_C, ← RingHom.comp_apply g,
        generic_boundedConstant red model, hC]
    · change g (affineChartRing red model φA dZ dW gauge hC hZ hW
        (algebraMap O[X] (asAffineRing O 3 F) X)) =
          rs (φA (algebraMap O[X] (asAffineRing O 3 F) X))
      rw [affineChartRing, ← RingHom.comp_apply (asAffineLift _ _ _ _), asAffineLift_base,
        coe_eval₂RingHom, eval₂_X, affine_restrict_Z red model φA dZ hZ]
  · change g (affineChartRing red model φA dZ dW gauge hC hZ hW (primeASGenerator 3 F)) =
      rs (φA (primeASGenerator 3 F))
    rw [affineChartRing, asAffineLift_generator, affine_restrict_W red model φA dW gauge hW]

include hgauge in
/-- **The reduction**: any `ρ` agreeing on constants, `Z` and `W` is `reduce ∘ affineChartRing`. -/
theorem affineChartRing_reduce (ρ : asAffineRing O 3 F →+* D)
    (hρC : ∀ o : O, ρ (algebraMap O[X] (asAffineRing O 3 F) (C o)) =
      algebraMap k[X] D (red.reduce (integralGaussCoefficient v o)))
    (hρZ : ρ (algebraMap O[X] (asAffineRing O 3 F) X) = dZ)
    (hρW : ρ (primeASGenerator 3 F) = dW) :
    (q).comp (affineChartRing red model φA dZ dW gauge hC hZ hW) = ρ := by
  apply asAdjoinRoot_ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro o
      change q (affineChartRing red model φA dZ dW gauge hC hZ hW
        (algebraMap O[X] (asAffineRing O 3 F) (C o))) = ρ (algebraMap O[X] (asAffineRing O 3 F) (C o))
      rw [affineChartRing, ← RingHom.comp_apply (asAffineLift _ _ _ _), asAffineLift_base,
        coe_eval₂RingHom, eval₂_C, boundedConstant, RingHom.comp_apply,
        reduce_boundedScalar red model, hρC]
    · change q (affineChartRing red model φA dZ dW gauge hC hZ hW
        (algebraMap O[X] (asAffineRing O 3 F) X)) = ρ (algebraMap O[X] (asAffineRing O 3 F) X)
      rw [affineChartRing, ← RingHom.comp_apply (asAffineLift _ _ _ _), asAffineLift_base,
        coe_eval₂RingHom, eval₂_X, reduce_bR red model, hρZ]
  · change q (affineChartRing red model φA dZ dW gauge hC hZ hW (primeASGenerator 3 F)) =
      ρ (primeASGenerator 3 F)
    rw [affineChartRing, asAffineLift_generator, affineW, RingHom.map_add, reduce_bR red model,
      reduce_boundedScalar_small red model _ hgauge, add_zero, hρW]

end Chart

end Katz.ComponentModel.OriginAffine

#print axioms Katz.ComponentModel.OriginAffine.affineChartRing_generic
#print axioms Katz.ComponentModel.OriginAffine.affineChartRing_reduce
