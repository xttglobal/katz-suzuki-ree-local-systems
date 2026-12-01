/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrymRationalSquare
import Ladic.QuadraticKummerAlgebra

/-! The squaring map is finite on the entire two-chart base. Its pullback
over each standard affine chart is the polynomial squaring map. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Ladic InfinityChart
open scoped LaurentPolynomial
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 5000
variable (k : Type) [Field k] [CharP k 3]

private theorem finiteQuadraticGenerator {R S : Type} [CommRing R] [Nontrivial R] [CommRing S]
    (c : R →+* S) (a : R) (x : S) (hx : x^2 = c a)
    (gen : ∀ B : Subring S, x ∈ B → (∀ t : R, c t ∈ B) → ∀ y, y ∈ B) : c.Finite := by
  letI := c.toAlgebra
  let H := quadraticKummerLift a x hx
  have onto : Function.Surjective H := gen H.toRingHom.range
    ⟨quadraticKummerGenerator a, quadraticKummerLift_generator a x hx⟩
    (fun t => ⟨algebraMap R (QuadraticKummerAlgebra a) t, H.commutes t⟩)
  exact Module.Finite.of_surjective H.toLinearMap onto

theorem squareAffine_finite : IsFinite (squareAffineLine k) := by
  rw [IsFinite.SpecMap_iff]
  apply finiteQuadraticGenerator (squarePolynomial k).toRingHom X X (by simp [squarePolynomial])
  intro B hx coeff p
  induction p using Polynomial.induction_on' with
  | add f g hf hg => exact B.add_mem hf hg
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial]
    exact B.mul_mem (by simpa [squarePolynomial] using coeff (C a)) (B.pow_mem hx m)

private theorem overlapPreserved (φ : k[X] →+* LaurentPolynomial k)
    (loc : letI := φ.toAlgebra; IsLocalization.Away (X : k[X]) (LaurentPolynomial k))
    (t : Spec (.of k[X])) :
    squareAffineLine k t ∈ Set.range (Spec.map (CommRingCat.ofHom φ)) ↔
      t ∈ Set.range (Spec.map (CommRingCat.ofHom φ)) := by
  letI := φ.toAlgebra
  letI : IsLocalization.Away X (LaurentPolynomial k) := loc
  have H : Set.range (PrimeSpectrum.comap φ) = (PrimeSpectrum.basicOpen (X : k[X]) : Set (PrimeSpectrum k[X])) :=
    PrimeSpectrum.localization_away_comap_range (LaurentPolynomial k) (X : k[X])
  change PrimeSpectrum.comap (squarePolynomial k).toRingHom t ∈ Set.range (PrimeSpectrum.comap φ) ↔ t ∈ Set.range (PrimeSpectrum.comap φ)
  rw [H]
  change (squarePolynomial k X ∉ t.asIdeal) ↔ X ∉ t.asIdeal
  rw [show squarePolynomial k X = X^2 by simp [squarePolynomial]]
  exact not_congr (t.isPrime.pow_mem_iff_mem 2 (by decide))

private theorem preimageChart {U V O Y : Scheme} (a : U ⟶ Y) (b : V ⟶ Y)
    (i : O ⟶ U) (j : O ⟶ V) (p : Y ⟶ Y) (u : U ⟶ U) (v : V ⟶ V)
    (cover : ∀ y : Y, (∃ t, a t=y) ∨ (∃ t, b t=y))
    (cross : ∀ x y, a x = b y ↔ ∃ z, i z = x ∧ j z = y)
    (hu : a ≫ p = u ≫ a) (hv : b ≫ p = v ≫ b)
    (overlap : ∀ y, v y ∈ Set.range j ↔ y ∈ Set.range j)
    [IsOpenImmersion a] : p ⁻¹ᵁ a.opensRange = a.opensRange := by
  ext y
  change (∃ s, a s = p y) ↔ ∃ s, a s = y
  rcases cover y with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact iff_of_true ⟨u x, (congrArg (fun h : U ⟶ Y => h x) hu).symm⟩ ⟨x,rfl⟩
  · have hit (t : V) : (∃ s, a s = b t) ↔ t ∈ Set.range j :=
      ⟨fun ⟨s,hs⟩ => let ⟨z,_,hz⟩ := (cross s t).mp hs; ⟨z,hz⟩,
       fun ⟨z,hz⟩ => ⟨i z, (cross _ _).mpr ⟨z,rfl,hz⟩⟩⟩
    rw [show p (b x)=b (v x) from congrArg (fun h : V ⟶ Y => h x) hv, hit, hit]
    exact overlap x

theorem squareRationalLine_finite : IsFinite (squareRationalLine k) := by
  let a := RationalBase.affine (K := k)
  let b := RationalBase.infinity (K := k)
  let i := RationalBase.negative (K := k)
  let j := RationalBase.positive (K := k)
  have cross (x y) : a x = b y ↔ ∃ z, i z=x ∧ j z=y := binaryGluing_eq_iff i j x y
  have rev (x y) : b x = a y ↔ ∃ z, j z=x ∧ i z=y := by
    rw [eq_comm, cross]
    simp only [and_comm]
  have left := preimageChart a b i j _ _ _ RationalBase.covered cross (affine_squareRationalLine k)
      (infinity_squareRationalLine k) (overlapPreserved k laurentCoordinate laurentCoordinate_localization)
  have right := preimageChart b a j i _ _ _ (fun z => (RationalBase.covered z).symm) rev
      (infinity_squareRationalLine k) (affine_squareRationalLine k)
      (overlapPreserved k oppositeCoordinate oppositeCoordinate_localization)
  exact property_of_binary_pullbacks @IsFinite a b RationalBase.covered (squareRationalLine k)
    a b _ _ (IsOpenImmersion.isPullback _ a a _ (affine_squareRationalLine k) left).flip
    (IsOpenImmersion.isPullback _ b b _ (infinity_squareRationalLine k) right).flip
    (squareAffine_finite k) (squareAffine_finite k)

end Ree.DefiningField.PrymModel
