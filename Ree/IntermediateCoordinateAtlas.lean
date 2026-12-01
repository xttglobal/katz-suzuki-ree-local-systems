/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCoordinateCharts
public import Ree.IntermediateChartScheme
public import Ladic.RationalChartFieldMap

/-! Four rational charts of the intermediate quotient, obtained by
choosing ordinary or inverse source and target coordinates. Every map is
identified with the constructed quotient through its generic map. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Polynomial

def reeIntermediateAtlasFieldMap (n : ℕ) (s t : Bool) :
    Base n →ₐ[LaurentTower.Constants n] Base n :=
  (baseCoordinateFieldEquiv n s).toAlgHom.comp
    ((reeIntermediateFieldEmbedding n).comp (baseCoordinateFieldEquiv n t).symm.toAlgHom)

def reeIntermediateAtlasCoordinate (n : ℕ) (s t : Bool) : Base n :=
  reeIntermediateAtlasFieldMap n s t RatFunc.X

theorem reeIntermediateAtlasCoordinate_ne_zero (n : ℕ) (s t : Bool) :
    reeIntermediateAtlasCoordinate n s t ≠ 0 :=
  (_root_.map_ne_zero (reeIntermediateAtlasFieldMap n s t)).mpr RatFunc.X_ne_zero

theorem reeIntermediateAtlasCoordinate_reciprocal (n : ℕ) (s : Bool) :
    reeIntermediateAtlasCoordinate n s true =
      (reeIntermediateAtlasCoordinate n s false)⁻¹ := by
  change baseCoordinateFieldEquiv n s
    (reeIntermediateFieldEmbedding n
      (Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n) RatFunc.X)) =
    (baseCoordinateFieldEquiv n s (reeIntermediateFieldEmbedding n RatFunc.X))⁻¹
  rw [Ladic.RationalInversion.coordinateInversion_X, map_inv₀, map_inv₀]

theorem reeIntermediateAtlasFieldMap_comp (n : ℕ) (s t : Bool) :
    (reeIntermediateAtlasFieldMap n s t).toRingHom.comp
      (baseCoordinateFieldEquiv n t).toRingHom =
    (baseCoordinateFieldEquiv n s).toRingHom.comp
      (reeIntermediateFieldEmbedding n).toRingHom := by
  apply RingHom.ext
  intro x
  change baseCoordinateFieldEquiv n s
    (reeIntermediateFieldEmbedding n
      ((baseCoordinateFieldEquiv n t).symm (baseCoordinateFieldEquiv n t x))) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

abbrev reeIntermediateAtlasRing (n : ℕ) (s t : Bool) :=
  Ladic.rationalChartRing (reeIntermediateAtlasCoordinate n s t).denom

def reeIntermediateAtlasSource (n : ℕ) (s t : Bool) :
    Spec (.of (reeIntermediateAtlasRing n s t)) ⟶ gluedBaseScheme n :=
  Spec.map (CommRingCat.ofHom (Ladic.rationalChartPolynomialMap
    (reeIntermediateAtlasCoordinate n s t).denom).toRingHom) ≫ baseCoordinateChart n s

instance reeIntermediateAtlasSource_open (n : ℕ) (s t : Bool) :
    IsOpenImmersion (reeIntermediateAtlasSource n s t) := by
  letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (PolynomialBase n) (reeIntermediateAtlasRing n s t)))) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway
      (R := .of (PolynomialBase n)) (reeIntermediateAtlasCoordinate n s t).denom
  exact inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (algebraMap (PolynomialBase n) (reeIntermediateAtlasRing n s t))) ≫ baseCoordinateChart n s))

def reeIntermediateAtlasMap (n : ℕ) (s t : Bool) :
    Spec (.of (reeIntermediateAtlasRing n s t)) ⟶ Spec (.of (PolynomialBase n)) :=
  Spec.map (CommRingCat.ofHom (aeval (Ladic.rationalChartCoordinate
    (reeIntermediateAtlasCoordinate n s t).num
    (reeIntermediateAtlasCoordinate n s t).denom)).toRingHom)

theorem reeIntermediateAtlasSource_generic (n : ℕ) (s t : Bool) :
    Spec.map (CommRingCat.ofHom (Ladic.rationalChartToFunctionField
      (reeIntermediateAtlasCoordinate n s t).denom
      (reeIntermediateAtlasCoordinate n s t).denom_ne_zero)) ≫
        reeIntermediateAtlasSource n s t =
      Spec.map (CommRingCat.ofHom (baseCoordinateFieldEquiv n s).toRingHom) ≫
        baseGenericPoint n := by
  rw [reeIntermediateAtlasSource, ← Category.assoc, ← Spec.map_comp,
    ← baseCoordinateChart_generic]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact Ladic.rationalChartToFunctionField_polynomial
    (reeIntermediateAtlasCoordinate n s t).denom
    (reeIntermediateAtlasCoordinate n s t).denom_ne_zero

theorem reeIntermediateAtlasMap_generic (n : ℕ) (s t : Bool) :
    Spec.map (CommRingCat.ofHom (Ladic.rationalChartToFunctionField
      (reeIntermediateAtlasCoordinate n s t).denom
      (reeIntermediateAtlasCoordinate n s t).denom_ne_zero)) ≫
        (reeIntermediateAtlasMap n s t ≫ baseCoordinateChart n t) =
      Spec.map (CommRingCat.ofHom (baseCoordinateFieldEquiv n s).toRingHom) ≫
        reeIntermediateGenericMap n := by
  let φ := Ladic.rationalChartToFunctionField (reeIntermediateAtlasCoordinate n s t).denom
    (reeIntermediateAtlasCoordinate n s t).denom_ne_zero
  let ψ : PolynomialBase n →+* reeIntermediateAtlasRing n s t :=
    (aeval (Ladic.rationalChartCoordinate (reeIntermediateAtlasCoordinate n s t).num
      (reeIntermediateAtlasCoordinate n s t).denom)).toRingHom
  have he : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom φ =
      CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n)) ≫
        CommRingCat.ofHom (reeIntermediateAtlasFieldMap n s t).toRingHom := by
    apply CommRingCat.hom_ext
    exact Ladic.rationalChartToFunctionField_aeval (reeIntermediateAtlasFieldMap n s t)
  have hc : CommRingCat.ofHom (baseCoordinateFieldEquiv n t).toRingHom ≫
      CommRingCat.ofHom (reeIntermediateAtlasFieldMap n s t).toRingHom =
      CommRingCat.ofHom (reeIntermediateFieldEmbedding n).toRingHom ≫
        CommRingCat.ofHom (baseCoordinateFieldEquiv n s).toRingHom := by
    apply CommRingCat.hom_ext
    exact reeIntermediateAtlasFieldMap_comp n s t
  change Spec.map (CommRingCat.ofHom φ) ≫
    (Spec.map (CommRingCat.ofHom ψ) ≫ baseCoordinateChart n t) = _
  rw [← Category.assoc, ← Spec.map_comp, he, Spec.map_comp, Category.assoc,
    baseCoordinateChart_generic, ← Category.assoc, ← Spec.map_comp, hc,
    Spec.map_comp, Category.assoc]
  rfl

theorem reeIntermediateAtlas_factor (n : ℕ) (s t : Bool) :
    reeIntermediateAtlasSource n s t ≫ reeIntermediateCurve n =
      reeIntermediateAtlasMap n s t ≫ baseCoordinateChart n t := by
  apply Ladic.rationalChart_hom_ext (reeIntermediateAtlasCoordinate n s t).denom
    (reeIntermediateAtlasCoordinate n s t).denom_ne_zero
  rw [← Category.assoc, reeIntermediateAtlasSource_generic, Category.assoc,
    reeIntermediateCurve_generic, reeIntermediateAtlasMap_generic]

end Ree.RationalEquationField
