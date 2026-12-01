/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OpenAffineChartConstants
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Group.Units.Hom
import Ree.ReeRationalBase

/-! Units of a polynomial open chart are base constants. The chart
section isomorphism and the structure morphism are retained. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

theorem nativePolynomialChartUnit_constant_coordinate
    (K : Type u) [Field K] {X : Scheme.{u}}
    (i : Spec (CommRingCat.of (Polynomial K)) ⟶ X) [IsOpenImmersion i]
    (f : Γ(X, i.opensRange)) (hf : IsUnit f) :
    ∃ a : K, a ≠ 0 ∧ (openAffineChartSectionsIso i).hom f = Polynomial.C a := by
  let e := (openAffineChartSectionsIso i).commRingCatIsoToRingEquiv
  have hu : IsUnit (e f) := IsUnit.map e.toRingHom hf
  obtain ⟨a, ha, h⟩ := Polynomial.isUnit_iff.mp hu
  exact ⟨a, ha.ne_zero, h.symm⟩

theorem nativePolynomialChartUnit_is_base_constant
    (K : Type u) [Field K] {X : Scheme.{u}}
    (i : Spec (CommRingCat.of (Polynomial K)) ⟶ X) [IsOpenImmersion i]
    (p : X ⟶ Spec (CommRingCat.of K))
    (w : i ≫ p = Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)))
    (f : Γ(X, i.opensRange)) (hf : IsUnit f) :
    ∃ a : K, a ≠ 0 ∧
      f = structuralConstantSection X (schemeGlobalConstants p) i.opensRange a := by
  obtain ⟨a, ha, h⟩ := nativePolynomialChartUnit_constant_coordinate K i f hf
  refine ⟨a, ha, ?_⟩
  apply (openAffineChartSectionsIso i).commRingCatIsoToRingEquiv.injective
  exact h.trans (openAffineChartSectionsIso_constant i p
    (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) w a).symm

end Ladic
namespace Ree.InfinityChart.RationalBase
open Ladic CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] [CharP K 3]

theorem nativeRationalBaseAffineUnit_is_base_constant
    (f : Γ(base (K := K), affine.opensRange)) (hf : IsUnit f) :
    ∃ a : K, a ≠ 0 ∧ f = structuralConstantSection (base (K := K))
      (schemeGlobalConstants structureMap) affine.opensRange a :=
  nativePolynomialChartUnit_is_base_constant K affine structureMap affine_structure f hf

theorem nativeRationalBaseInfinityUnit_is_base_constant
    (f : Γ(base (K := K), infinity.opensRange)) (hf : IsUnit f) :
    ∃ a : K, a ≠ 0 ∧ f = structuralConstantSection (base (K := K))
      (schemeGlobalConstants structureMap) infinity.opensRange a :=
  nativePolynomialChartUnit_is_base_constant K infinity structureMap infinity_structure f hf

end Ree.InfinityChart.RationalBase
