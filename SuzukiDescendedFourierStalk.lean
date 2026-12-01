/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiDescendedFibre
import SuzukiFiniteCoverStalk
import SuzukiFourierCoverInclusion

/-! At inverse parameter t⁻¹, compact-support base change for finite
covers identifies the Fourier summand inside the cohomology of the
same polynomial tensor chart used by specialization. -/
noncomputable section
namespace Suzuki.DescendedFibre
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Polynomial
open Katz.GaussChartSpecialization Suzuki.FiniteCoverStalk
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {k K F : Type} [Field k] [CharP k 2] [Field K] [CharP K 2] [Algebra k K]
  [Field F] [Algebra K F] [CharP F 2] [IsAlgClosed F]
local instance : Algebra K[X] F[X] := (Polynomial.mapRingHom (algebraMap K F)).toAlgebra

theorem descendedFourierStalk_embeds (n ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    (compare : FiniteCoverBaseChange ℓ) (t : Kˣ)
    {P : Scheme} (j : Spec (.of (Tensor (F := F) n t)) ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of F)) [IsProper p]
    (hOver : j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap F[X] (Tensor (F := F) n t)).comp C)))
    (pair : (F ≃ₐ[K] F) → CompactPairAut j)
    (affine : ∀ σ, (pair σ).affine.hom ≫ geometricMap (k := k) n t = geometricMap (k := k) n t)
    (proper : ∀ σ, (pair σ).proper.hom ≫ p = p ≫ (geometricFieldIso σ).hom) :
    CoverInclusion.Embeds (k := k) (Y := Spec (.of F)) (ι := F ≃ₐ[K] F)
      (H := CompactHOne (fourthCoefficientField ℓ) j)
      (family (k := k) n) ℓ (coverParameterPoint (k := k) (F := F) (↑t⁻¹ : K))
      (fun σ : F ≃ₐ[K] F => (geometricFieldIso σ).hom) (parameterPoint_fixed (k := k) (↑t⁻¹ : K))
      (fun σ => compactHOneAction (fourthCoefficientField ℓ) (pair σ)) := by
  let f := family (k := k) n
  let U := wittProetaleObject f
  letI : IsFinite U.hom := inferInstanceAs (IsFinite (wittCoverMap f))
  letI : Etale U.hom := inferInstanceAs (Etale (wittCoverMap f))
  let b := coverParameterPoint (k := k) (F := F) (↑t⁻¹ : K)
  have sq : IsPullback (geometricMap (k := k) (F := F) n t) (j ≫ p)
      (U.hom ≫ actualAiryProjection) b := by
    rw [hOver]
    exact geometricSquare (k := k) (F := F) n t
  obtain ⟨e, semilinear, _⟩ := compare hℓ U b (geometricMap (k := k) n t) j p sq
  exact CoverInclusion.transport (k := k) (Y := Spec (.of F)) (ι := F ≃ₐ[K] F)
    (H := CompactHOne (fourthCoefficientField ℓ) j) f ℓ b (fun σ => (geometricFieldIso σ).hom)
    (parameterPoint_fixed (k := k) (↑t⁻¹ : K)) (fun σ => compactHOneAction _ (pair σ)) e
    (fun σ => semilinear (geometricFieldIso σ) (parameterPoint_fixed (k := k) (↑t⁻¹ : K) σ)
      (pair σ) (affine σ) (proper σ))

end Suzuki.DescendedFibre
