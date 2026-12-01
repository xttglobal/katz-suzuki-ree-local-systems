/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ValuationPolynomialUnitGaussCompletion
import Mathlib.RingTheory.TensorProduct.Maps

/-! Valuation-preserving scalar maps on a completed Gauss disc and the
tensor algebra maps used to transport semilinear chart actions. -/
noncomputable section
namespace Suzuki
open Polynomial Ladic UniformSpace
open scoped TensorProduct

section Gauss

variable {K L : Type} [Field K] [Field L]
    (v : Valuation K NNReal) (w : Valuation L NNReal)
    (φ : K →+* L) (hφ : ∀ x, w (φ x) = v x)

private def gaussPolynomialCoefficientMap :
    unitGaussPolynomial v →+* unitGaussPolynomial w :=
  WithAbs.map (polynomialUnitGaussAbsoluteValue v) (polynomialUnitGaussAbsoluteValue w)
    (Polynomial.mapRingHom φ)

include hφ in
private theorem gaussPolynomialCoefficientMap_isometry :
    Isometry (gaussPolynomialCoefficientMap v w φ) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro f
  change (f.ofAbs.map φ).gaussNorm (valuationRealAbsoluteValue w) 1 =
    f.ofAbs.gaussNorm (valuationRealAbsoluteValue v) 1
  have norm_eq {F : Type} [Field F] (u : Valuation F NNReal) (p : F[X]) :
      p.gaussNorm (valuationRealAbsoluteValue u) 1 =
        ⨆ i : ℕ, (u (p.coeff i) : ℝ) := by
    rw [← Polynomial.gaussNorm_coe_powerSeries (valuationRealAbsoluteValue u) p
      (c := 1) (by norm_num), PowerSeries.gaussNorm_eq]
    simp only [Polynomial.coeff_coe, one_pow, mul_one]
    rfl
  rw [norm_eq, norm_eq]
  simp only [Polynomial.coeff_map, hφ]

/-- Scalar extension on restricted power series, induced by the coefficient
embedding on polynomials and the original Gauss norm. -/
def gaussCoefficientMap : unitGaussCompletion v →+* unitGaussCompletion w :=
  Completion.mapRingHom (gaussPolynomialCoefficientMap v w φ)
    (gaussPolynomialCoefficientMap_isometry v w φ hφ).continuous

theorem gaussCoefficientMap_isometry : Isometry (gaussCoefficientMap v w φ hφ) :=
  (gaussPolynomialCoefficientMap_isometry v w φ hφ).completion_map

theorem gaussCoefficientMap_embedding (p : K[X]) :
    gaussCoefficientMap v w φ hφ (polynomialUnitGaussEmbedding v p) =
      polynomialUnitGaussEmbedding w (p.map φ) := by
  change Completion.mapRingHom (gaussPolynomialCoefficientMap v w φ)
    (gaussPolynomialCoefficientMap_isometry v w φ hφ).continuous
    (WithAbs.toAbs (polynomialUnitGaussAbsoluteValue v) p) = _
  rw [Completion.mapRingHom_coe]
  rfl

end Gauss

section Semilinear

variable {K L : Type} [Field K] [Field L]
    (v : Valuation K NNReal) (w : Valuation L NNReal)
    (φ : K →+* L) (hφ : ∀ x, w (φ x) = v x)
    (σ : L ≃+* L) (hσ : ∀ x, w (σ x) = w x)

/-- The coefficient automorphism of the completion fixes the disc coordinate. -/
def gaussCoefficientAut : unitGaussCompletion w ≃+* unitGaussCompletion w := by
  let e := WithAbs.congr (polynomialUnitGaussAbsoluteValue w) (polynomialUnitGaussAbsoluteValue w)
    (Polynomial.mapEquiv σ)
  have hf : Continuous e := (gaussPolynomialCoefficientMap_isometry w w σ.toRingHom hσ).continuous
  have hσ' (x : L) : w (σ.symm x) = w x := by simpa only [RingEquiv.apply_symm_apply] using (hσ (σ.symm x)).symm
  have hb : Continuous e.symm :=
    (gaussPolynomialCoefficientMap_isometry w w σ.symm.toRingHom hσ').continuous
  exact Completion.mapRingEquiv e hf hb

theorem gaussCoefficientAut_apply (x : unitGaussCompletion w) :
    gaussCoefficientAut w σ hσ x = gaussCoefficientMap w w σ.toRingHom hσ x := rfl

theorem gaussCoefficientAut_embedding (p : L[X]) :
    gaussCoefficientAut w σ hσ (polynomialUnitGaussEmbedding w p) =
      polynomialUnitGaussEmbedding w (p.map σ.toRingHom) :=
  gaussCoefficientMap_embedding w w σ.toRingHom hσ p

/-- If the field automorphism fixes the field of definition, it fixes the
entire completed chart algebra over that field. -/
theorem gaussCoefficientAut_fixes (hfix : ∀ x, σ (φ x) = φ x)
    (x : unitGaussCompletion v) :
    gaussCoefficientAut w σ hσ (gaussCoefficientMap v w φ hφ x) =
      gaussCoefficientMap v w φ hφ x := by
  induction x using Completion.induction_on with
  | hp =>
    apply isClosed_eq
    · exact ((gaussCoefficientMap_isometry w w σ.toRingHom hσ).continuous).comp
        (gaussCoefficientMap_isometry v w φ hφ).continuous
    · exact (gaussCoefficientMap_isometry v w φ hφ).continuous
  | ih p =>
    change gaussCoefficientAut w σ hσ
      (gaussCoefficientMap v w φ hφ (polynomialUnitGaussEmbedding v p.ofAbs)) =
        gaussCoefficientMap v w φ hφ (polynomialUnitGaussEmbedding v p.ofAbs)
    simp only [gaussCoefficientMap_embedding, gaussCoefficientAut_embedding, Polynomial.map_map,
      show σ.toRingHom.comp φ = φ from RingHom.ext hfix]

end Semilinear

section Tensor
variable {B L R A : Type*} [CommRing B] [CommRing L] [CommRing R] [CommRing A]
    [Algebra B L] [Algebra B R] [Algebra B A]

/-- On the scalar extension of an algebra defined over the fixed ring,
the semilinear action is on the coefficient factor alone. -/
def tensorCoefficientAut (σ : L ≃ₐ[B] L) : L ⊗[B] A ≃ₐ[B] L ⊗[B] A :=
  Algebra.TensorProduct.congr σ AlgEquiv.refl

theorem tensorCoefficientAut_natural (f : L →ₐ[B] R)
    (σ : L ≃ₐ[B] L) (τ : R ≃ₐ[B] R)
    (h : τ.toAlgHom.comp f = f.comp σ.toAlgHom) (x : L ⊗[B] A) :
    tensorCoefficientAut τ (Algebra.TensorProduct.map f (AlgHom.id B A) x) =
      Algebra.TensorProduct.map f (AlgHom.id B A) (tensorCoefficientAut σ x) := by
  have hmap : (Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id B A)).comp
      (Algebra.TensorProduct.map f (AlgHom.id B A)) =
      (Algebra.TensorProduct.map f (AlgHom.id B A)).comp
        (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id B A)) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp, h]
  exact DFunLike.congr_fun hmap x

variable [Algebra L R] [IsScalarTower B L R]

/-- The chart restriction is the coefficient map on the scalar
extension, after cancelling the intermediate scalar base. -/
theorem cancelBaseChange_restrict (x : L ⊗[B] A) :
    Algebra.TensorProduct.cancelBaseChange B L R R A
        ((1 : R) ⊗ₜ[L] x) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom B L R) (AlgHom.id B A) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul l a => simp [Algebra.smul_def]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

/-- Associativity of scalar extension intertwines the coefficient actions
over the smaller and intermediate scalar rings. -/
theorem cancelBaseChange_coefficientAut (σ : R ≃ₐ[L] R) (x : R ⊗[L] (L ⊗[B] A)) :
    tensorCoefficientAut (σ.restrictScalars B) (Algebra.TensorProduct.cancelBaseChange B L R R A x) =
      Algebra.TensorProduct.cancelBaseChange B L R R A (tensorCoefficientAut σ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp only [TensorProduct.tmul_add, map_add, hy₁, hy₂]
    | tmul l a => simp [tensorCoefficientAut, Algebra.smul_def]

end Tensor

section LiftChart

variable {B D R S A C : Type*} [CommRing B] [CommRing D] [CommRing R] [CommRing S]
    [CommRing A] [CommRing C]
    [Algebra B R] [Algebra D R] [Algebra B S] [Algebra D S]
    [Algebra R S] [IsScalarTower B R S] [IsScalarTower D R S]
    [Algebra B A] [Algebra D C]

/-- Base change preserves the chosen chart isomorphism itself. -/
def extendTensorChart (e : R ⊗[B] A ≃ₐ[R] R ⊗[D] C) :
    S ⊗[B] A ≃ₐ[S] S ⊗[D] C :=
  (Algebra.TensorProduct.cancelBaseChange B R S S A).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans
      (Algebra.TensorProduct.cancelBaseChange D R S S C))

/-- A scalar automorphism fixing the field of definition commutes with
base change of its chart isomorphism. -/
theorem extendTensorChart_coefficientAut
    (e : R ⊗[B] A ≃ₐ[R] R ⊗[D] C) (σ : S ≃ₐ[R] S) (x : S ⊗[B] A) :
    extendTensorChart e (tensorCoefficientAut (σ.restrictScalars B) x) =
      tensorCoefficientAut (σ.restrictScalars D) (extendTensorChart e x) := by
  let cA := Algebra.TensorProduct.cancelBaseChange B R S S A
  let cC := Algebra.TensorProduct.cancelBaseChange D R S S C
  let E : S ⊗[R] (R ⊗[B] A) ≃ₐ[S] S ⊗[R] (R ⊗[D] C) :=
    Algebra.TensorProduct.congr AlgEquiv.refl e
  have hA : cA.symm (tensorCoefficientAut (σ.restrictScalars B) x) =
      tensorCoefficientAut σ (cA.symm x) := by
    apply cA.injective
    rw [AlgEquiv.apply_symm_apply, ← cancelBaseChange_coefficientAut σ, AlgEquiv.apply_symm_apply]
  have hE (y : S ⊗[R] (R ⊗[B] A)) :
      E (tensorCoefficientAut σ y) = tensorCoefficientAut σ (E y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s a => simp [E, tensorCoefficientAut]
  change cC (E (cA.symm (tensorCoefficientAut (σ.restrictScalars B) x))) = _
  rw [hA, hE]
  exact (cancelBaseChange_coefficientAut σ (E (cA.symm x))).symm

end LiftChart

end Suzuki
