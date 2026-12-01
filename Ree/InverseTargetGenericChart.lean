/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCoordinateCharts
public import Ree.IntermediateQuotientCurve

/-! The reciprocal quotient coordinate describes the same generic maps
over the inverse target chart, with no change to the proper curves. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

def reeQuotientInversePolynomialEmbedding (n : ℕ) : PolynomialBase n →+* embeddedField n :=
  (reeQuotientFieldEmbedding n).toRingHom.comp
    ((Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)).toRingHom.comp
      (algebraMap (PolynomialBase n) (Base n)))

def reeIntermediateInversePolynomialEmbedding (n : ℕ) : PolynomialBase n →+* Base n :=
  (reeIntermediateFieldEmbedding n).toRingHom.comp
    ((Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)).toRingHom.comp
      (algebraMap (PolynomialBase n) (Base n)))

theorem baseInversePolynomialChart_twisted_generic (n : ℕ) :
    Spec.map (CommRingCat.ofHom
      ((Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)).toRingHom.comp
        (algebraMap (PolynomialBase n) (Base n)))) ≫ baseInversePolynomialChart n =
      baseGenericPoint n := by
  let σ := Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)
  have he : CommRingCat.ofHom σ.symm.toRingHom ≫ CommRingCat.ofHom σ.toRingHom =
      𝟙 (CommRingCat.of (Base n)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact σ.apply_symm_apply
  calc
    _ = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n))) ≫
          baseInversePolynomialChart n) := by
      rw [← Category.assoc, ← Spec.map_comp]
      rfl
    _ = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫ baseGenericPoint n) :=
      congrArg (fun f => Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ f)
        (baseInversePolynomialChart_generic n)
    _ = _ := by
      rw [← Category.assoc, ← Spec.map_comp, he, Spec.map_id, Category.id_comp]

theorem reeQuotientInverseGenericMap_eq (n : ℕ) :
    Spec.map (CommRingCat.ofHom (reeQuotientInversePolynomialEmbedding n)) ≫
      baseInversePolynomialChart n = reeQuotientGenericMap n := by
  calc
    _ = Spec.map (CommRingCat.ofHom (reeQuotientFieldEmbedding n).toRingHom) ≫
        (Spec.map (CommRingCat.ofHom
          ((Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)).toRingHom.comp
            (algebraMap (PolynomialBase n) (Base n)))) ≫ baseInversePolynomialChart n) := by
      rw [← Category.assoc, ← Spec.map_comp]
      rfl
    _ = Spec.map (CommRingCat.ofHom (reeQuotientFieldEmbedding n).toRingHom) ≫
        baseGenericPoint n := by rw [baseInversePolynomialChart_twisted_generic]
    _ = _ := by
      rw [baseGenericPoint_chart, ← Category.assoc, ← Spec.map_comp]
      rfl

theorem reeIntermediateInverseGenericMap_eq (n : ℕ) :
    Spec.map (CommRingCat.ofHom (reeIntermediateInversePolynomialEmbedding n)) ≫
      baseInversePolynomialChart n = reeIntermediateGenericMap n := by
  calc
    _ = Spec.map (CommRingCat.ofHom (reeIntermediateFieldEmbedding n).toRingHom) ≫
        (Spec.map (CommRingCat.ofHom
          ((Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)).toRingHom.comp
            (algebraMap (PolynomialBase n) (Base n)))) ≫ baseInversePolynomialChart n) := by
      rw [← Category.assoc, ← Spec.map_comp]
      rfl
    _ = _ := by
      rw [baseInversePolynomialChart_twisted_generic]
      rfl

end Ree.RationalEquationField
