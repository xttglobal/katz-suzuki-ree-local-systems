/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryInverseChartForward
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.TensorProduct.Basic

/-! The inverse monic model has the same original Witt cover on its Laurent
overlap. The forward map hits both original generators after multiplication
by Laurent units; a basis gives surjectivity, and equal finite free rank
four gives injectivity. -/
noncomputable section
namespace Suzuki
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

def originalAiryInverseLaurentBaseAlgebra : Algebra K[X] (LaurentPolynomial K) :=
  (LaurentPolynomial.invert.toRingHom.comp Polynomial.toLaurent).toAlgebra

def originalAiryInverseLaurentEquiv (n : ℕ) (a : K) :
    letI := originalAiryInverseLaurentBaseAlgebra (K := K)
    letI : Module K[X] (LaurentPolynomial K) := Algebra.toModule
    letI : SMul K[X] (LaurentPolynomial K) := Algebra.toSMul
    LaurentPolynomial K ⊗[K[X]] OriginalAiryInverseMonicAlgebra n a ≃ₐ[LaurentPolynomial K]
      OriginalAiryLaurentAlgebra n a := by
  letI := originalAiryInverseLaurentBaseAlgebra (K := K)
  letI : Module K[X] (LaurentPolynomial K) := Algebra.toModule
  letI : SMul K[X] (LaurentPolynomial K) := Algebra.toSMul
  let L := LaurentPolynomial K
  let E := OriginalAiryInverseMonicAlgebra n a
  let B := OriginalAiryLaurentAlgebra n a
  let T := L ⊗[K[X]] E
  letI : Algebra K[X] B :=
    ((algebraMap L B).comp (algebraMap K[X] L)).toAlgebra
  letI : Module K[X] B := Algebra.toModule
  letI : SMul K[X] B := Algebra.toSMul
  letI : SMul L B := Algebra.toSMul
  letI : IsScalarTower K[X] L B := IsScalarTower.of_algebraMap_eq' rfl
  let φ : E →ₐ[K[X]] B :=
    { originalAiryInverseChartForward n a with
      commutes' := fun p => by
        change originalAiryInverseChartForward n a
          (AdjoinRoot.of (originalAiryInverseSecondPolynomial n a)
            (AdjoinRoot.of (originalAiryInverseFirstPolynomial n) p)) = _
        simp only [originalAiryInverseChartForward, AdjoinRoot.algebraMap_eq,
          AdjoinRoot.lift_of, originalAiryInverseFirstForward]
        rfl }
  let F : T →ₐ[L] B := AlgHom.liftEquiv K[X] L E B φ
  let v₀ : T := LaurentPolynomial.T (e n) ⊗ₜ[K[X]]
    algebraMap (OriginalAiryInverseFirstAlgebra K n) E
      (AdjoinRoot.root (originalAiryInverseFirstPolynomial n))
  let v₁ : T := LaurentPolynomial.T (originalAirySecondWeight n a) ⊗ₜ[K[X]]
    AdjoinRoot.root (originalAiryInverseSecondPolynomial n a)
  have h₀ : F v₀ = wittGeneratorZero (OriginalAiryLaurentPhase n a) := by
    rw [show F v₀ = algebraMap L B (LaurentPolynomial.T (e n)) *
      φ (algebraMap (OriginalAiryInverseFirstAlgebra K n) E
        (AdjoinRoot.root (originalAiryInverseFirstPolynomial n))) from
          (by simpa only [Algebra.smul_def] using
            (AlgHom.liftEquiv_tmul (S := L) φ (LaurentPolynomial.T (e n))
              (algebraMap (OriginalAiryInverseFirstAlgebra K n) E
                (AdjoinRoot.root (originalAiryInverseFirstPolynomial n)))))]
    change algebraMap L B (LaurentPolynomial.T (e n)) *
      originalAiryInverseChartForward n a
        (algebraMap (OriginalAiryInverseFirstAlgebra K n) E
          (AdjoinRoot.root (originalAiryInverseFirstPolynomial n))) = _
    rw [originalAiryInverseChartForward, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of,
      originalAiryInverseFirstForward, AdjoinRoot.lift_root]
    change algebraMap L B (LaurentPolynomial.T (e n)) *
      (algebraMap L B (LaurentPolynomial.T (-(e n : ℤ))) *
        wittGeneratorZero (OriginalAiryLaurentPhase n a)) = _
    rw [← mul_assoc, ← map_mul, ← LaurentPolynomial.T_add]
    simp only [add_neg_cancel, LaurentPolynomial.T_zero, map_one, one_mul]
  have h₁ : F v₁ = wittGeneratorOne (OriginalAiryLaurentPhase n a) := by
    rw [show F v₁ = algebraMap L B (LaurentPolynomial.T (originalAirySecondWeight n a)) *
      φ (AdjoinRoot.root (originalAiryInverseSecondPolynomial n a)) from
        (by simpa only [Algebra.smul_def] using
          (AlgHom.liftEquiv_tmul (S := L) φ
            (LaurentPolynomial.T (originalAirySecondWeight n a))
            (AdjoinRoot.root (originalAiryInverseSecondPolynomial n a))))]
    change algebraMap L B (LaurentPolynomial.T (originalAirySecondWeight n a)) *
      originalAiryInverseChartForward n a
        (AdjoinRoot.root (originalAiryInverseSecondPolynomial n a)) = _
    rw [originalAiryInverseChartForward, AdjoinRoot.lift_root]
    change algebraMap L B (LaurentPolynomial.T (originalAirySecondWeight n a)) *
      (algebraMap L B (LaurentPolynomial.T (-(originalAirySecondWeight n a : ℤ))) *
        wittGeneratorOne (OriginalAiryLaurentPhase n a)) = _
    rw [← mul_assoc, ← map_mul, ← LaurentPolynomial.T_add]
    simp only [add_neg_cancel, LaurentPolynomial.T_zero, map_one, one_mul]
  let b := wittBasis (OriginalAiryLaurentPhase n a)
  let back : B →ₗ[L] T := b.constr L (fun ij => v₀ ^ ij.1.val * v₁ ^ ij.2.val)
  have hback : F.toLinearMap.comp back = LinearMap.id := by
    apply b.ext
    intro ij
    change F (back (b ij)) = b ij
    rw [show back (b ij) = v₀ ^ ij.1.val * v₁ ^ ij.2.val from
      b.constr_basis L (fun ij => v₀ ^ ij.1.val * v₁ ^ ij.2.val) ij]
    rw [map_mul, map_pow, map_pow, h₀, h₁]
    exact (wittBasis_apply (OriginalAiryLaurentPhase n a) ij).symm
  have hsurj : Function.Surjective F := by
    intro y
    refine ⟨back y, ?_⟩
    exact congrArg (fun f : B →ₗ[L] B => f y) hback
  letI : Module.Free K[X] E := (originalAiryInverseMonicAlgebra_free_rank n a).1
  have hdim : Module.finrank L T ≤ Module.finrank L B := by
    rw [Module.finrank_baseChange, (originalAiryInverseMonicAlgebra_free_rank n a).2,
      wittAlgebra_finrank]
  exact AlgEquiv.ofBijective F
    (OrzechProperty.bijective_of_surjective_of_finrank_le F.toLinearMap hsurj hdim)

end Suzuki
