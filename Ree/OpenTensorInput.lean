/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TensorInput
public import Ladic.CoefficientDisjointSupport
public import Mathlib.AlgebraicGeometry.OpenImmersion

@[expose] public section

/-! # Extension of the Ree tensor input by zero
The Laurent-polynomial localization gives the inclusion G_m -> A^1. Its
inverse image recovers the tensor input.
-/
namespace Ree
open CategoryTheory AlgebraicGeometry Ladic
variable (K : Type) [CommRing K]

noncomputable def multiplicativeLineInclusion :
    Spec (.of (LaurentPolynomial K)) ⟶ Spec (.of (Polynomial K)) :=
  Spec.map (CommRingCat.ofHom Polynomial.toLaurent)

instance multiplicativeLineInclusion_isOpenImmersion :
    IsOpenImmersion (multiplicativeLineInclusion K) := by
  change IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (LaurentPolynomial K))))
  exact AlgebraicGeometry.IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial K)

theorem multiplicativeLineInclusion_range :
    Set.range (multiplicativeLineInclusion K) =
      (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) : Set (PrimeSpectrum (Polynomial K))) :=
  PrimeSpectrum.localization_away_comap_range (LaurentPolynomial K) Polynomial.X

noncomputable def affineLineZeroSection : Spec (.of K) ⟶ Spec (.of (Polynomial K)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))

theorem multiplicativeLineInclusion_disjoint_zeroSection :
    Disjoint (Set.range (multiplicativeLineInclusion K)) (Set.range (affineLineZeroSection K)) := by
  change Disjoint
    (Set.range (PrimeSpectrum.comap (algebraMap (Polynomial K) (LaurentPolynomial K))))
    (Set.range (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : K))))
  rw [PrimeSpectrum.localization_away_comap_range (LaurentPolynomial K) Polynomial.X,
    Set.disjoint_left]
  rintro p hp ⟨y, rfl⟩
  change Polynomial.X ∉ Ideal.comap (Polynomial.evalRingHom (0 : K)) y.asIdeal at hp
  apply hp
  change Polynomial.eval (0 : K) Polynomial.X ∈ y.asIdeal
  simp

variable [Nontrivial K] [CharP K 3] (ℓ : ℕ) [Fact ℓ.Prime]

noncomputable def openTensorInputSheaf (n : ℕ) :
    SheafOfModules.{1}
      (largeCoefficientRing (Spec (.of (Polynomial K))) (primeCoefficientField 3 ℓ)) :=
  (largeCoefficientOpenExtension (primeCoefficientField 3 ℓ) (multiplicativeLineInclusion K)).obj
    (tensorInputSheaf K ℓ n)

noncomputable def openTensorInputSheaf_pullbackIso (n : ℕ) :
    (largeCoefficientPullback (primeCoefficientField 3 ℓ) (multiplicativeLineInclusion K)).obj
      (openTensorInputSheaf K ℓ n) ≅ tensorInputSheaf K ℓ n :=
  (largeCoefficientOpenExtensionPullbackIso (primeCoefficientField 3 ℓ)
    (multiplicativeLineInclusion K)).app (tensorInputSheaf K ℓ n)

theorem openTensorInputSheaf_pullback_isLisse (n : ℕ) :
    IsLisseOfRank
      ((largeCoefficientPullback (primeCoefficientField 3 ℓ) (multiplicativeLineInclusion K)).obj
        (openTensorInputSheaf K ℓ n)) 1 := by
  obtain ⟨I, U, hU, h⟩ := tensorInputSheaf_isLisse K ℓ n
  refine ⟨I, U, hU, fun i => ?_⟩
  obtain ⟨e⟩ := h i
  exact ⟨(SheafOfModules.overFunctor _ (U i)).mapIso
    (openTensorInputSheaf_pullbackIso K ℓ n) ≪≫ e⟩

theorem openTensorInputSheaf_zeroSection_isZero (n : ℕ) :
    Limits.IsZero
      ((largeCoefficientPullback (primeCoefficientField 3 ℓ) (affineLineZeroSection K)).obj
        (openTensorInputSheaf K ℓ n)) :=
  largeCoefficientPullback_openExtension_isZero (primeCoefficientField 3 ℓ)
    (multiplicativeLineInclusion K) (affineLineZeroSection K)
    (multiplicativeLineInclusion_disjoint_zeroSection K) (tensorInputSheaf K ℓ n)
end Ree
