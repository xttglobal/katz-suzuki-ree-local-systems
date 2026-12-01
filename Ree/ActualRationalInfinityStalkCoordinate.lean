/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.RationalActualPointCover
import Ladic.IdentifiedChartStalkCoordinate

/-! The reciprocal parameter is the polynomial inverse-chart germ at
infinity on the original proper rational base. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace Polynomial
set_option autoImplicit false

def actualRationalInfinityStalkCoordinate (n : ℕ) :
    (gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n) :=
  Ladic.identifiedChartStalkCoordinate (baseCoordinateChart n true)
    ⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩ X

private theorem inverseChartDiagram (n : ℕ) :
    Spec.map (CommRingCat.ofHom ((baseCoordinateFieldEquiv n true).symm.toRingHom.comp
      (algebraMap (PolynomialBase n) (Base n)))) ≫ baseCoordinateChart n true =
        baseGenericPoint n := by
  let σ := (baseCoordinateFieldEquiv n true).toRingEquiv
  have hσ : CommRingCat.ofHom σ.toRingHom ≫
      CommRingCat.ofHom σ.symm.toRingHom = 𝟙 (CommRingCat.of (Base n)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact σ.symm_apply_apply x
  calc
    _ = Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫ (Spec.map (CommRingCat.ofHom
      (algebraMap (PolynomialBase n) (Base n))) ≫ baseCoordinateChart n true) := by
        rw [← Category.assoc, ← Spec.map_comp]
        rfl
    _ = Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ baseGenericPoint n) :=
      congrArg (fun f => Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫ f)
        (baseCoordinateChart_generic n true)
    _ = _ := by
      rw [← Category.assoc, ← Spec.map_comp, hσ, Spec.map_id, Category.id_comp]

theorem actualRationalInfinityStalkCoordinate_field (n : ℕ) :
    baseFunctionFieldEquiv n
      (algebraMap ((gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n))
        (gluedBaseScheme n).functionField (actualRationalInfinityStalkCoordinate n)) =
      (RatFunc.X : Base n)⁻¹ := by
  have h := Ladic.identifiedChartStalkCoordinate_fractionField
    (baseCoordinateChart n true) (baseFunctionFieldEquiv n)
    (baseCoordinateFieldEquiv n true).symm.toRingEquiv (inverseChartDiagram n)
    ⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩ (X : PolynomialBase n)
  refine h.trans ?_
  rw [RatFunc.algebraMap_X]
  exact Ladic.RationalInversion.coordinateInversion_X (LaurentTower.Constants n)

end Ree.RationalEquationField
