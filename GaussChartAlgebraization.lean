/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSmoothLevels
import AdicLevelEquivalence

/-! The bounded model is the adic completion of the algebraic base
change of the residue curve to the valuation ring. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial Algebra.TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 850000
set_option maxRecDepth 2000

private def tensorCoefficientLevel (k O D : Type) [CommRing k] [CommRing O] [CommRing D]
    [Algebra k O] [Algebra k D] (p : O) (n : ℕ) :
    (O ⧸ (Ideal.span {p})^n) ⊗[k] D ≃+* (O ⊗[k] D) ⧸ (Ideal.span {p ⊗ₜ[k] (1:D)})^n := by
  let I := (Ideal.span {p})^n
  have eq : I.map (algebraMap O (O ⊗[k] D)) = (Ideal.span {p ⊗ₜ[k] (1:D)})^n := by
    rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton]; rfl
  exact (Algebra.TensorProduct.quotientTensorEquiv (R := k) k D O I).toRingEquiv.trans (Ideal.quotEquivOfEq eq)

private theorem tensorCoefficientLevel_tmul (k O D : Type) [CommRing k] [CommRing O] [CommRing D]
    [Algebra k O] [Algebra k D] (p : O) (n : ℕ) (b : O) (a : D) :
    tensorCoefficientLevel k O D p n ((Ideal.Quotient.mk _ b) ⊗ₜ[k] a) =
      Ideal.Quotient.mk _ (b ⊗ₜ[k] a) := rfl

variable {L k : Type} [Field L] [Field k] (v : Valuation L NNReal)
    (c : k →+* L) (unit : ∀ x : k, x ≠ 0 → v (c x) = 1)
    (D : Type) [CommRing D] [Algebra k[X] D]

abbrev constantAlgebraicChart :=
  letI : Algebra k v.valuationSubring := (chartConstantLift v c unit).toAlgebra
  letI : Algebra k D := ((algebraMap k[X] D).comp Polynomial.C).toAlgebra
  v.valuationSubring ⊗[k] D

def constantChartIdeal (π : L) (small : v π < 1) : Ideal (constantAlgebraicChart v c unit D) := by
  letI : Algebra k v.valuationSubring := (chartConstantLift v c unit).toAlgebra
  letI : Algebra k D := ((algebraMap k[X] D).comp Polynomial.C).toAlgebra
  exact Ideal.span {(⟨π,small.le⟩ : v.valuationSubring) ⊗ₜ[k] (1 : D)}

variable (π : L) (nz : π ≠ 0) (small : v π < 1)

def formalLevelComparison (n : ℕ) :
    constantAlgebraicChart v c unit D ⧸ (constantChartIdeal v c unit D π small)^n ≃+*
      boundedChartLevel v c unit D π small n := by
  letI : Algebra k v.valuationSubring := (chartConstantLift v c unit).toAlgebra
  letI : Algebra k D := ((algebraMap k[X] D).comp Polynomial.C).toAlgebra
  exact (tensorCoefficientLevel k v.valuationSubring D ⟨π, small.le⟩ n).symm.trans
    (boundedChart_constant_thickening v c unit D π nz small n)

theorem formalLevelComparison_tmul (n : ℕ) (b : v.valuationSubring) (a : D) :
    letI : Algebra k v.valuationSubring := (chartConstantLift v c unit).toAlgebra
    letI : Algebra k D := ((algebraMap k[X] D).comp Polynomial.C).toAlgebra
    letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
    formalLevelComparison v c unit D π nz small n (Ideal.Quotient.mk _ (b ⊗ₜ[k] a)) =
      Ideal.Quotient.mk _ (integralGaussCoefficient v b ⊗ₜ[k[X]] a) := by
  letI : Algebra k v.valuationSubring := (chartConstantLift v c unit).toAlgebra
  letI : Algebra k D := ((algebraMap k[X] D).comp Polynomial.C).toAlgebra
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  let e := tensorCoefficientLevel k v.valuationSubring D ⟨π,small.le⟩ n
  let g := boundedChart_constant_thickening v c unit D π nz small n
  change g (e.symm (Ideal.Quotient.mk _ (b ⊗ₜ[k] a))) = _
  have h : e.symm (Ideal.Quotient.mk _ (b ⊗ₜ[k] a)) = (Ideal.Quotient.mk _ b) ⊗ₜ[k] a :=
    e.symm_apply_eq.mpr (tensorCoefficientLevel_tmul k v.valuationSubring D ⟨π,small.le⟩ n b a).symm
  exact (congrArg g h).trans (boundedChart_constant_thickening_tmul v c unit D π nz small n b a)

private theorem tensorMapsAgree {k A D S : Type} [CommRing k] [CommRing A] [CommRing D] [CommRing S]
    [Algebra k A] [Algebra k D] (f g : A ⊗[k] D →+* S)
    (pure : ∀ b a, f (b ⊗ₜ[k] a) = g (b ⊗ₜ[k] a)) (z : A ⊗[k] D) : f z = g z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b a => exact pure b a
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem formalLevelComparison_natural {m n : ℕ} (h : m ≤ n)
    (x : constantAlgebraicChart v c unit D ⧸ (constantChartIdeal v c unit D π small)^n) :
    Ideal.Quotient.factorPow (Ideal.span {chartUniformizer v c unit D π small}) h
      (formalLevelComparison v c unit D π nz small n x) =
    formalLevelComparison v c unit D π nz small m (Ideal.Quotient.factorPow _ h x) := by
  letI : Algebra k v.valuationSubring := (chartConstantLift v c unit).toAlgebra
  letI : Algebra k D := ((algebraMap k[X] D).comp Polynomial.C).toAlgebra
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  let fn := (formalLevelComparison v c unit D π nz small n).toRingHom
  let fm := (formalLevelComparison v c unit D π nz small m).toRingHom
  let out := Ideal.Quotient.factorPow (Ideal.span {chartUniformizer v c unit D π small}) h
  let I := constantChartIdeal v c unit D π small
  let left : constantAlgebraicChart v c unit D →+* boundedChartLevel v c unit D π small m :=
    (out.comp fn).comp (Ideal.Quotient.mk (I^n))
  let right : constantAlgebraicChart v c unit D →+* boundedChartLevel v c unit D π small m :=
    fm.comp ((Ideal.Quotient.factorPow I h).comp (Ideal.Quotient.mk (I^n)))
  change left a = right a
  refine tensorMapsAgree (k := k) (A := v.valuationSubring) (D := D) (S := boundedChartLevel v c unit D π small m) left right ?_ a
  intro b w
  change out (formalLevelComparison v c unit D π nz small n
    (Ideal.Quotient.mk _ (b ⊗ₜ[k] w))) = formalLevelComparison v c unit D π nz small m
    (Ideal.Quotient.mk _ (b ⊗ₜ[k] w))
  rw [formalLevelComparison_tmul, formalLevelComparison_tmul]
  rfl

def boundedChart_as_algebraic_completion [Module.Free k[X] D] [Module.Finite k[X] D] :
    AdicCompletion (constantChartIdeal v c unit D π small) (constantAlgebraicChart v c unit D) ≃+*
      boundedConstantPullback v c unit D := by
  let J := Ideal.span {chartUniformizer v c unit D π small}
  letI : IsAdicComplete J (boundedConstantPullback v c unit D) := boundedChart_complete v c unit D π nz small
  let e := adicEquivOfLevels (constantChartIdeal v c unit D π small) J
    (formalLevelComparison v c unit D π nz small) (formalLevelComparison_natural v c unit D π nz small)
  exact e.trans (AdicCompletion.ofAlgEquiv J).toRingEquiv.symm

theorem boundedChart_as_algebraic_completion_mod [Module.Free k[X] D] [Module.Finite k[X] D]
    (n : ℕ) (x : AdicCompletion (constantChartIdeal v c unit D π small) (constantAlgebraicChart v c unit D)) :
    Ideal.Quotient.mk ((Ideal.span {chartUniformizer v c unit D π small})^n)
      (boundedChart_as_algebraic_completion v c unit D π nz small x) =
      formalLevelComparison v c unit D π nz small n (AdicCompletion.evalₐ _ n x) := by
  let I := constantChartIdeal v c unit D π small
  let J := Ideal.span {chartUniformizer v c unit D π small}
  letI : IsAdicComplete J (boundedConstantPullback v c unit D) := boundedChart_complete v c unit D π nz small
  let e := formalLevelComparison v c unit D π nz small
  let h := @formalLevelComparison_natural _ _ _ _ v c unit D _ _ π nz small
  change Ideal.Quotient.mk (J^n) ((AdicCompletion.ofAlgEquiv J).symm (adicEquivOfLevels I J e h x)) = _
  rw [AdicCompletion.mk_ofAlgEquiv_symm, adicEquivOfLevels_eval]

end Katz.GaussChartSpecialization
