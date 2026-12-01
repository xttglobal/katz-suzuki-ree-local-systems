/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateChartKaehler
public import Ladic.RationalChartGeneric
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-! The rational chart with coordinate P/Q is an open restriction of the
constructed intermediate quotient morphism. Equality follows from the proved
generic map and separatedness. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Polynomial

def reeIntermediateChartSource (n : ℕ) :
    Spec (.of (reeIntermediateChartRing n)) ⟶ gluedBaseScheme n :=
  Spec.map (CommRingCat.ofHom
    (Ladic.rationalChartPolynomialMap (reeIntermediateCoordinate n).denom).toRingHom) ≫
      affineBaseToGlued n

instance reeIntermediateChartSource_open (n : ℕ) :
    IsOpenImmersion (reeIntermediateChartSource n) := by
  letI : IsOpenImmersion (X := Spec (.of (PolynomialBase n))) (affineBaseToGlued n) :=
    affineBaseToGlued_open n
  letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (PolynomialBase n) (reeIntermediateChartRing n)))) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway
      (R := .of (PolynomialBase n)) (reeIntermediateCoordinate n).denom
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (algebraMap (PolynomialBase n) (reeIntermediateChartRing n))) ≫ affineBaseToGlued n)
  infer_instance

def reeIntermediateChartMap (n : ℕ) :
    Spec (.of (reeIntermediateChartRing n)) ⟶ Spec (.of (PolynomialBase n)) :=
  Spec.map (CommRingCat.ofHom
    (aeval (Ladic.rationalChartCoordinate
      (reeIntermediateCoordinate n).num (reeIntermediateCoordinate n).denom)).toRingHom)

theorem reeIntermediateChartSource_generic (n : ℕ) :
    Spec.map (CommRingCat.ofHom (Ladic.rationalChartToFunctionField
      (reeIntermediateCoordinate n).denom (reeIntermediateCoordinate n).denom_ne_zero)) ≫
        reeIntermediateChartSource n = baseGenericPoint n := by
  rw [reeIntermediateChartSource, ← Category.assoc, ← Spec.map_comp, baseGenericPoint_chart]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact Ladic.rationalChartToFunctionField_polynomial
    (reeIntermediateCoordinate n).denom (reeIntermediateCoordinate n).denom_ne_zero

theorem reeIntermediateChartMap_functionField (n : ℕ) :
    (Ladic.rationalChartToFunctionField (reeIntermediateCoordinate n).denom
      (reeIntermediateCoordinate n).denom_ne_zero).comp
        (aeval (Ladic.rationalChartCoordinate
          (reeIntermediateCoordinate n).num (reeIntermediateCoordinate n).denom)).toRingHom =
      (reeIntermediateFieldEmbedding n).toRingHom.comp
        (algebraMap (PolynomialBase n) (Base n)) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
    change Ladic.rationalChartToFunctionField _ _
        (Ladic.rationalChartPolynomialMap _ (C c)) =
      reeIntermediateFieldEmbedding n (algebraMap (LaurentTower.Constants n) (Base n) c)
    rw [Ladic.rationalChartToFunctionField_polynomial, (reeIntermediateFieldEmbedding n).commutes]
    rfl
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_X, RatFunc.algebraMap_X]
    exact reeIntermediateChart_coordinate n

theorem reeIntermediateChartMap_generic (n : ℕ) :
    Spec.map (CommRingCat.ofHom (Ladic.rationalChartToFunctionField
      (reeIntermediateCoordinate n).denom (reeIntermediateCoordinate n).denom_ne_zero)) ≫
        (reeIntermediateChartMap n ≫ affineBaseToGlued n) =
      reeIntermediateGenericMap n := by
  let φ := Ladic.rationalChartToFunctionField
    (reeIntermediateCoordinate n).denom (reeIntermediateCoordinate n).denom_ne_zero
  let ψ : PolynomialBase n →+* reeIntermediateChartRing n :=
    (aeval (Ladic.rationalChartCoordinate
      (reeIntermediateCoordinate n).num (reeIntermediateCoordinate n).denom)).toRingHom
  have he : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom φ =
      CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n)) ≫
        CommRingCat.ofHom (reeIntermediateFieldEmbedding n).toRingHom := by
    apply CommRingCat.hom_ext
    exact reeIntermediateChartMap_functionField n
  change Spec.map (CommRingCat.ofHom φ) ≫
    (Spec.map (CommRingCat.ofHom ψ) ≫ affineBaseToGlued n) = _
  rw [← Category.assoc, ← Spec.map_comp, he, Spec.map_comp, Category.assoc,
    ← baseGenericPoint_chart]
  rfl

theorem reeIntermediateChart_factor (n : ℕ) :
    reeIntermediateChartSource n ≫ reeIntermediateCurve n =
      reeIntermediateChartMap n ≫ affineBaseToGlued n := by
  apply Ladic.rationalChart_hom_ext (reeIntermediateCoordinate n).denom
    (reeIntermediateCoordinate n).denom_ne_zero
  rw [← Category.assoc, reeIntermediateChartSource_generic,
    reeIntermediateCurve_generic, reeIntermediateChartMap_generic]

end Ree.RationalEquationField
