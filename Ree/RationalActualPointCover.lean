/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PolynomialPointCoordinates
public import Ree.RationalCoordinateCharts
public import Ree.RationalSeparated
public import Ree.OffMarkedSchemeTameDifferent
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The original rational base has precisely its ordinary constant
points, its inverse-chart origin, and its generic point. The overlap
and the exclusion of infinity from the ordinary chart are proved. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial TopologicalSpace
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

def baseFinitePoint (n : ℕ) (c : LaurentTower.Constants n) : gluedBaseScheme n :=
  baseCoordinateChart n false ⟨Ladic.polynomialPointIdeal c, inferInstance⟩

def baseInfinityPoint (n : ℕ) : gluedBaseScheme n :=
  baseCoordinateChart n true ⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩

theorem inversePolynomialPoint_coordinate_mem (n : ℕ) (P : PrimeSpectrum (PolynomialBase n)) :
    infinityCoordinate n ∈ ((baseInversePolynomialIso n).hom P).asIdeal ↔ X ∈ P.asIdeal := by
  change (Ladic.RationalInversion.polynomialEquiv (LaurentTower.Constants n)).symm
    ((Ladic.RationalInversion.polynomialEquiv (LaurentTower.Constants n)) X) ∈ P.asIdeal ↔ _
  rw [AlgEquiv.symm_apply_apply]

theorem baseInversePoint_nonzero_mem_affine (n : ℕ) (c : LaurentTower.Constants n) (hc : c ≠ 0) :
    baseCoordinateChart n true ⟨Ladic.polynomialPointIdeal c, inferInstance⟩ ∈
      Set.range (affineBaseToGlued n) := by
  let P : PrimeSpectrum (PolynomialBase n) := ⟨Ladic.polynomialPointIdeal c, inferInstance⟩
  have hp : infinityCoordinate n ∉ ((baseInversePolynomialIso n).hom P).asIdeal := by
    rw [inversePolynomialPoint_coordinate_mem, Ladic.polynomialPointIdeal_X_mem_iff]
    exact hc
  have hr : (baseInversePolynomialIso n).hom P ∈ Set.range (overlapBaseToInfinity n) := by
    change _ ∈ Set.range (PrimeSpectrum.comap (algebraMap (infinityBase n) (overlapBase n)))
    rw [PrimeSpectrum.localization_away_comap_range (overlapBase n) (infinityCoordinate n)]
    exact hp
  obtain ⟨w, hw⟩ := hr
  refine ⟨overlapBaseToAffine n w, ?_⟩
  have he := congrArg (fun k : overlapBaseScheme n ⟶ gluedBaseScheme n => k w)
    (pushout.condition (f := overlapBaseToAffine n) (g := overlapBaseToInfinity n))
  change affineBaseToGlued n (overlapBaseToAffine n w) =
    infinityBaseToGlued n ((baseInversePolynomialIso n).hom P)
  exact he.trans (congrArg (infinityBaseToGlued n) hw)

theorem baseInfinityPoint_not_mem_affine (n : ℕ) :
    baseInfinityPoint n ∉ Set.range (affineBaseToGlued n) := by
  rintro ⟨P, hP⟩
  let Z : PrimeSpectrum (PolynomialBase n) :=
    ⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩
  have he : affineBaseToGlued n P = infinityBaseToGlued n ((baseInversePolynomialIso n).hom Z) := hP
  obtain ⟨w, _, hw⟩ := Scheme.exists_preimage_of_isPullback (baseCharts_pullback n) P
    ((baseInversePolynomialIso n).hom Z) he
  have hr : (baseInversePolynomialIso n).hom Z ∈ Set.range (overlapBaseToInfinity n) := ⟨w, hw⟩
  change _ ∈ Set.range (PrimeSpectrum.comap (algebraMap (infinityBase n) (overlapBase n))) at hr
  rw [PrimeSpectrum.localization_away_comap_range (overlapBase n) (infinityCoordinate n)] at hr
  apply hr
  rw [inversePolynomialPoint_coordinate_mem, Ladic.polynomialPointIdeal_X_mem_iff]

theorem baseNonGeneric_actualPoint_cover (n : ℕ) (y : gluedBaseScheme n)
    (hy : y ≠ genericPoint (gluedBaseScheme n)) :
    (∃ c : LaurentTower.Constants n, baseFinitePoint n c = y) ∨ y = baseInfinityPoint n := by
  obtain ⟨s, c, rfl⟩ := baseCoordinateChart_nonGeneric_point n y hy
  cases s
  · exact Or.inl ⟨c, rfl⟩
  · by_cases hc : c = 0
    · subst c
      exact Or.inr rfl
    · obtain ⟨P, hP⟩ := baseInversePoint_nonzero_mem_affine n c hc
      have hne := Ladic.openChart_nonGeneric_prime_ne_bot (affineBaseToGlued n) P (hP.trans_ne hy)
      obtain ⟨d, hd⟩ := Ladic.polynomialPrime_eq_point P.asIdeal hne
      exact Or.inl ⟨d, (congrArg (affineBaseToGlued n) (PrimeSpectrum.ext hd)).symm.trans hP⟩

theorem baseFinitePoint_injective (n : ℕ) : Function.Injective (baseFinitePoint n) := by
  intro c d h
  exact Ladic.polynomialPointIdeal_injective
    (congrArg PrimeSpectrum.asIdeal ((baseCoordinateChart n false).isOpenEmbedding.injective h))

theorem baseFinitePoint_nonGeneric (n : ℕ) (c : LaurentTower.Constants n) :
    baseFinitePoint n c ≠ genericPoint (gluedBaseScheme n) :=
  Ladic.openChart_polynomialPoint_nonGeneric (baseCoordinateChart n false) c

theorem baseInfinityPoint_nonGeneric (n : ℕ) :
    baseInfinityPoint n ≠ genericPoint (gluedBaseScheme n) :=
  Ladic.openChart_polynomialPoint_nonGeneric (baseCoordinateChart n true) 0

end Ree.RationalEquationField
