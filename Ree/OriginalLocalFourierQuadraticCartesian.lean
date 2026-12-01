/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierQuadraticProperFinite
public import Ladic.SchemeBinaryPullback

/-! The W=x²/s proper map has the affine and infinity chart pullback
squares. The Laurent overlaps are identified by their localization ranges;
the scheme-theoretic squares follow from open immersion pullback criteria
and native binary gluing. -/

@[expose] public noncomputable section
namespace Ree.InfinityChart
open Polynomial Ladic CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open scoped LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem originalFourierQuadraticAffineBasicOpen (s : Kˣ) (p : PrimeSpectrum K[X]) :
    (originalFourierQuadraticAffineRingHom s X ∉ p.asIdeal) ↔ (X ∉ p.asIdeal) := by
  change (Polynomial.eval₂ C (C (↑s⁻¹ : K) * X ^ 2) X ∉ p.asIdeal) ↔ (X ∉ p.asIdeal)
  rw [Polynomial.eval₂_X]
  have hu : IsUnit (C (↑s⁻¹ : K) : K[X]) := (s⁻¹).isUnit.map C
  constructor
  · intro h hx
    exact h (p.asIdeal.mul_mem_left _ (p.asIdeal.pow_mem_of_mem hx 2 (by decide)))
  · intro h
    apply p.isPrime.mul_notMem
    · exact Ideal.notMem_of_isUnit p.asIdeal hu
    · intro hp
      exact h (p.isPrime.mem_of_pow_mem 2 hp)

private theorem originalQuadraticPositiveRange :
    Set.range (RationalBase.positive (K := K)) = (↑(PrimeSpectrum.basicOpen (X : K[X])) : Set (PrimeSpectrum K[X])) := by
  letI := (laurentCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  letI := laurentCoordinate_localization (K := K)
  change Set.range (PrimeSpectrum.comap (algebraMap K[X] K[T;T⁻¹])) = _
  exact PrimeSpectrum.localization_away_comap_range K[T;T⁻¹] X

private theorem originalQuadraticNegativeRange :
    Set.range (RationalBase.negative (K := K)) = (↑(PrimeSpectrum.basicOpen (X : K[X])) : Set (PrimeSpectrum K[X])) := by
  letI := (oppositeCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  letI := oppositeCoordinate_localization (K := K)
  change Set.range (PrimeSpectrum.comap (algebraMap K[X] K[T;T⁻¹])) = _
  exact PrimeSpectrum.localization_away_comap_range K[T;T⁻¹] X

def originalFourierQuadraticOverlapMap (s : Kˣ) :
    Spec (.of K[T;T⁻¹]) ⟶ Spec (.of K[T;T⁻¹]) :=
  Spec.map (CommRingCat.ofHom (originalFourierQuadraticOverlapRingHom s))

theorem originalFourierQuadraticInfinityOverlap_cartesian (s : Kˣ) :
    IsPullback RationalBase.positive (originalFourierQuadraticOverlapMap s)
      (originalFourierQuadraticInfinityMap s) (RationalBase.positive (K := K)) := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback
  · change Spec.map (CommRingCat.ofHom laurentCoordinate) ≫
        Spec.map (CommRingCat.ofHom (originalFourierQuadraticInfinityRingHom s)) =
      Spec.map (CommRingCat.ofHom (originalFourierQuadraticOverlapRingHom s)) ≫
        Spec.map (CommRingCat.ofHom laurentCoordinate)
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact originalFourierQuadraticInfinityOverlap s
  · apply Opens.ext
    apply Set.ext
    intro p
    change originalFourierQuadraticInfinityMap s p ∈ Set.range RationalBase.positive ↔
      p ∈ Set.range RationalBase.positive
    rw [originalFourierQuadraticInfinityMap_inverseAffine, originalQuadraticPositiveRange]
    change originalFourierQuadraticAffineRingHom s⁻¹ X ∉ p.asIdeal ↔ X ∉ p.asIdeal
    exact originalFourierQuadraticAffineBasicOpen s⁻¹ p

theorem originalFourierQuadraticAffineOverlap_cartesian (s : Kˣ) :
    IsPullback RationalBase.negative (originalFourierQuadraticOverlapMap s)
      (originalFourierQuadraticAffineMap s) (RationalBase.negative (K := K)) := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback
  · change Spec.map (CommRingCat.ofHom oppositeCoordinate) ≫
        Spec.map (CommRingCat.ofHom (originalFourierQuadraticAffineRingHom s)) =
      Spec.map (CommRingCat.ofHom (originalFourierQuadraticOverlapRingHom s)) ≫
        Spec.map (CommRingCat.ofHom oppositeCoordinate)
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact originalFourierQuadraticAffineOverlap s
  · apply Opens.ext
    apply Set.ext
    intro p
    change originalFourierQuadraticAffineMap s p ∈ Set.range RationalBase.negative ↔
      p ∈ Set.range RationalBase.negative
    rw [originalQuadraticNegativeRange]
    change originalFourierQuadraticAffineRingHom s X ∉ p.asIdeal ↔ X ∉ p.asIdeal
    exact originalFourierQuadraticAffineBasicOpen s p

theorem originalFourierQuadraticCompactification_affine_cartesian (s : Kˣ) :
    IsPullback RationalBase.affine (originalFourierQuadraticAffineMap s)
      (originalFourierQuadraticCompactification s) (RationalBase.affine (K := K)) :=
  binaryGluing_pullback_left RationalBase.negative RationalBase.positive
    RationalBase.negative RationalBase.positive
    (originalFourierQuadraticAffineMap s) (originalFourierQuadraticInfinityMap s)
    (originalFourierQuadraticOverlapMap s) (originalFourierQuadraticCompactification s)
    (originalFourierQuadraticCompactification_affine s)
    (originalFourierQuadraticCompactification_infinity s)
    (originalFourierQuadraticInfinityOverlap_cartesian s)

theorem originalFourierQuadraticCompactification_infinity_cartesian (s : Kˣ) :
    IsPullback RationalBase.infinity (originalFourierQuadraticInfinityMap s)
      (originalFourierQuadraticCompactification s) (RationalBase.infinity (K := K)) :=
  binaryGluing_pullback_right RationalBase.negative RationalBase.positive
    RationalBase.negative RationalBase.positive
    (originalFourierQuadraticAffineMap s) (originalFourierQuadraticInfinityMap s)
    (originalFourierQuadraticOverlapMap s) (originalFourierQuadraticCompactification s)
    (originalFourierQuadraticCompactification_affine s)
    (originalFourierQuadraticCompactification_infinity s)
    (originalFourierQuadraticAffineOverlap_cartesian s)

end Ree.InfinityChart
