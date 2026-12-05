/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeInfinityChart
public import Ladic.SchemeBinaryGluing
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.AlgebraicGeometry.OpenImmersion

@[expose] public noncomputable section

/-! # Gluing the affine curve to its infinity chart

The overlap is the Artin–Schreier algebra with phase f(u⁻¹). Both maps
into this algebra are proved to be localizations of the chart rings at
their coordinate functions. Their spectra are therefore open immersions,
and their scheme pushout has the original affine curve and the explicit
infinity chart as jointly covering open subschemes.

This is classical affine scheme gluing. The phase and its published
attribution are those of ReeInfinityChart. The localization and scheme
pushout arguments use the Mathlib constructions. Smoothness and
properness are proved in ReeCurveSmooth (`gluedStructure_smooth_proper`).
-/

namespace Ree.InfinityChart
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct LaurentPolynomial

variable {K : Type} [Field K] [CharP K 3]

theorem laurentCoordinate_eq_algebraMap :
    laurentCoordinate (K := K) = algebraMap K[X] K[T;T⁻¹] := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [laurentCoordinate, LaurentPolynomial.algebraMap_eq_toLaurent]
  · simp [laurentCoordinate, LaurentPolynomial.algebraMap_eq_toLaurent]

theorem oppositeCoordinate_eq_invert :
    oppositeCoordinate (K := K) =
      LaurentPolynomial.invert.toRingHom.comp (algebraMap K[X] K[T;T⁻¹]) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [oppositeCoordinate, LaurentPolynomial.algebraMap_eq_toLaurent]
  · simp [oppositeCoordinate, LaurentPolynomial.algebraMap_eq_toLaurent]

theorem laurentCoordinate_localization :
    letI := (laurentCoordinate (K := K)).toAlgebra
    letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
    IsLocalization.Away (X : K[X]) K[T;T⁻¹] := by
  rw [laurentCoordinate_eq_algebraMap, toAlgebra_algebraMap]
  infer_instance

theorem oppositeCoordinate_localization :
    letI := (oppositeCoordinate (K := K)).toAlgebra
    letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
    IsLocalization.Away (X : K[X]) K[T;T⁻¹] := by
  rw [oppositeCoordinate_eq_invert]
  exact (IsLocalization.isLocalization_iff_of_ringEquiv
    (Submonoid.powers (X : K[X])) LaurentPolynomial.invert.toRingEquiv).mp
      (inferInstanceAs (IsLocalization.Away (X : K[X]) K[T;T⁻¹]))

/-- The common coordinate algebra, with no hypothetical overlap data. -/
abbrev OverlapAlgebra (n : ℕ) (s : K) := PrimeASAlgebra 3 (oppositePhase n s)

def infinityOverlapMap (n : ℕ) (s : K) (hs : s ≠ 0) :
    CoordinateAlgebra n s →+* OverlapAlgebra n s := by
  letI := (laurentCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  exact (tensorOverlapEquiv n s hs).toRingHom.comp
    Algebra.TensorProduct.includeRight.toRingHom

def affineOverlapMap (n : ℕ) (s : K) :
    QuadraticLocalCurveAlgebra n s →+* OverlapAlgebra n s := by
  letI := (oppositeCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  exact (affineTensorOverlapEquiv n s).toRingHom.comp
    Algebra.TensorProduct.includeRight.toRingHom

/-- The infinity comparison is the principal open where u is invertible. -/
theorem infinityOverlapMap_localization (n : ℕ) (s : K) (hs : s ≠ 0) :
    letI := (infinityOverlapMap n s hs).toAlgebra
    IsLocalization.Away (algebraMap K[X] (CoordinateAlgebra n s) X)
      (OverlapAlgebra n s) := by
  letI := (laurentCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  letI : IsLocalization.Away (X : K[X]) K[T;T⁻¹] := laurentCoordinate_localization
  letI := Algebra.TensorProduct.rightAlgebra (R := K[X])
    (A := K[T;T⁻¹]) (B := CoordinateAlgebra n s)
  exact (IsLocalization.isLocalization_iff_of_ringEquiv
    (Submonoid.powers (algebraMap K[X] (CoordinateAlgebra n s) X))
      (tensorOverlapEquiv n s hs).toRingEquiv).mp
        (inferInstanceAs (IsLocalization.Away
          (algebraMap K[X] (CoordinateAlgebra n s) X)
          (K[T;T⁻¹] ⊗[K[X]] CoordinateAlgebra n s)))

/-- The affine comparison is the principal open where X is invertible. -/
theorem affineOverlapMap_localization (n : ℕ) (s : K) :
    letI := (affineOverlapMap n s).toAlgebra
    IsLocalization.Away (algebraMap K[X] (QuadraticLocalCurveAlgebra n s) X)
      (OverlapAlgebra n s) := by
  letI := (oppositeCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  letI : IsLocalization.Away (X : K[X]) K[T;T⁻¹] := oppositeCoordinate_localization
  letI := Algebra.TensorProduct.rightAlgebra (R := K[X])
    (A := K[T;T⁻¹]) (B := QuadraticLocalCurveAlgebra n s)
  exact (IsLocalization.isLocalization_iff_of_ringEquiv
    (Submonoid.powers (algebraMap K[X] (QuadraticLocalCurveAlgebra n s) X))
      (affineTensorOverlapEquiv n s).toRingEquiv).mp
        (inferInstanceAs (IsLocalization.Away
          (algebraMap K[X] (QuadraticLocalCurveAlgebra n s) X)
          (K[T;T⁻¹] ⊗[K[X]] QuadraticLocalCurveAlgebra n s)))

def overlap (n : ℕ) (s : K) : Scheme := Spec (.of (OverlapAlgebra n s))

def toInfinity (n : ℕ) (s : K) (hs : s ≠ 0) : overlap n s ⟶ chart n s :=
  Spec.map (CommRingCat.ofHom (infinityOverlapMap n s hs))

def toAffine (n : ℕ) (s : K) : overlap n s ⟶ quadraticLocalCurve n s :=
  Spec.map (CommRingCat.ofHom (affineOverlapMap n s))

instance toInfinity_isOpenImmersion (n : ℕ) (s : K) (hs : s ≠ 0) :
    IsOpenImmersion (toInfinity n s hs) := by
  letI := (infinityOverlapMap n s hs).toAlgebra
  letI := infinityOverlapMap_localization n s hs
  exact IsOpenImmersion.of_isLocalization
    (algebraMap K[X] (CoordinateAlgebra n s) X)

instance toAffine_isOpenImmersion (n : ℕ) (s : K) :
    IsOpenImmersion (toAffine n s) := by
  letI := (affineOverlapMap n s).toAlgebra
  letI := affineOverlapMap_localization n s
  exact IsOpenImmersion.of_isLocalization
    (algebraMap K[X] (QuadraticLocalCurveAlgebra n s) X)

/-- The scheme obtained by adjoining this infinity chart. -/
def gluedCurve (n : ℕ) (s : K) (hs : s ≠ 0) : Scheme :=
  pushout (toAffine n s) (toInfinity n s hs)

def affineInclusion (n : ℕ) (s : K) (hs : s ≠ 0) :
    quadraticLocalCurve n s ⟶ gluedCurve n s hs :=
  pushout.inl (toAffine n s) (toInfinity n s hs)

def infinityInclusion (n : ℕ) (s : K) (hs : s ≠ 0) :
    chart n s ⟶ gluedCurve n s hs :=
  pushout.inr (toAffine n s) (toInfinity n s hs)

theorem chartInclusions_open (n : ℕ) (s : K) (hs : s ≠ 0) :
    IsOpenImmersion (affineInclusion n s hs) ∧
      IsOpenImmersion (infinityInclusion n s hs) :=
  binaryGluing_open (toAffine n s) (toInfinity n s hs)

theorem chartInclusions_cover (n : ℕ) (s : K) (hs : s ≠ 0)
    (z : (gluedCurve n s hs).carrier) :
    (∃ x : quadraticLocalCurve n s, affineInclusion n s hs x = z) ∨
      (∃ y : chart n s, infinityInclusion n s hs y = z) :=
  binaryGluing_jointly_surjective (toAffine n s) (toInfinity n s hs) z

theorem chartInclusions_agree (n : ℕ) (s : K) (hs : s ≠ 0) :
    toAffine n s ≫ affineInclusion n s hs =
      toInfinity n s hs ≫ infinityInclusion n s hs :=
  pushout.condition

theorem infinityOverlapMap_constants (n : ℕ) (s : K) (hs : s ≠ 0) :
    (infinityOverlapMap n s hs).comp
        ((algebraMap K[X] (CoordinateAlgebra n s)).comp C) =
      (algebraMap K[T;T⁻¹] (OverlapAlgebra n s)).comp LaurentPolynomial.C := by
  letI := (laurentCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  ext k
  change (tensorOverlapEquiv n s hs)
      (Algebra.TensorProduct.includeRight (algebraMap K[X] (CoordinateAlgebra n s) (C k))) = _
  rw [AlgHom.commutes]
  change (tensorOverlapEquiv n s hs)
      (algebraMap K[T;T⁻¹] (K[T;T⁻¹] ⊗[K[X]] CoordinateAlgebra n s)
        (laurentCoordinate (C k))) = _
  rw [AlgEquiv.commutes]
  simp [laurentCoordinate]

theorem affineOverlapMap_constants (n : ℕ) (s : K) :
    (affineOverlapMap n s).comp
        ((algebraMap K[X] (QuadraticLocalCurveAlgebra n s)).comp C) =
      (algebraMap K[T;T⁻¹] (OverlapAlgebra n s)).comp LaurentPolynomial.C := by
  letI := (oppositeCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  ext k
  change (affineTensorOverlapEquiv n s)
      (Algebra.TensorProduct.includeRight
        (algebraMap K[X] (QuadraticLocalCurveAlgebra n s) (C k))) = _
  rw [AlgHom.commutes]
  change (affineTensorOverlapEquiv n s)
      (algebraMap K[T;T⁻¹] (K[T;T⁻¹] ⊗[K[X]] QuadraticLocalCurveAlgebra n s)
        (oppositeCoordinate (C k))) = _
  rw [AlgEquiv.commutes]
  simp [oppositeCoordinate]

def infinityStructure (n : ℕ) (s : K) : chart n s ⟶ Spec (.of K) :=
  projection n s ≫ Spec.map (CommRingCat.ofHom (C : K →+* K[X]))

theorem structures_agree (n : ℕ) (s : K) (hs : s ≠ 0) :
    toAffine n s ≫ quadraticLocalCurveStructure n s =
      toInfinity n s hs ≫ infinityStructure n s := by
  change Spec.map (CommRingCat.ofHom (affineOverlapMap n s)) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap K[X] (QuadraticLocalCurveAlgebra n s))) ≫
        Spec.map (CommRingCat.ofHom (C : K →+* K[X]))) =
    Spec.map (CommRingCat.ofHom (infinityOverlapMap n s hs)) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap K[X] (CoordinateAlgebra n s))) ≫
        Spec.map (CommRingCat.ofHom (C : K →+* K[X])))
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp,
    affineOverlapMap_constants, infinityOverlapMap_constants]

/-- The glued scheme is over K, with the specified chart structures. -/
def gluedStructure (n : ℕ) (s : K) (hs : s ≠ 0) :
    gluedCurve n s hs ⟶ Spec (.of K) :=
  pushout.desc (quadraticLocalCurveStructure n s) (infinityStructure n s)
    (structures_agree n s hs)

@[simp] theorem affineInclusion_structure (n : ℕ) (s : K) (hs : s ≠ 0) :
    affineInclusion n s hs ≫ gluedStructure n s hs = quadraticLocalCurveStructure n s :=
  pushout.inl_desc _ _ _

@[simp] theorem infinityInclusion_structure (n : ℕ) (s : K) (hs : s ≠ 0) :
    infinityInclusion n s hs ≫ gluedStructure n s hs = infinityStructure n s :=
  pushout.inr_desc _ _ _

end Ree.InfinityChart
