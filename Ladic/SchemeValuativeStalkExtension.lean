/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

theorem specStalkFieldMap_fromSpecStalk (X : Scheme.{u}) [IsIntegral X] (x : X) :
    Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
        X.fromSpecStalk x = X.fromSpecStalk (genericPoint X) := by
  change Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
      X.fromSpecStalk x = X.fromSpecStalk (genericPoint X)
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)

/-- A map from the generic point into a proper target extends to any
valuation stalk of its integral source, over the given base. -/
theorem proper_genericMap_extends_stalk {X Y S : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ S) (sY : Y ⟶ S) [IsProper sY]
    (f : Spec X.functionField ⟶ Y)
    (hf : f ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)
    (x : X) [ValuationRing (X.presheaf.stalk x)] :
    ∃ g : Spec (X.presheaf.stalk x) ⟶ Y,
      Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫ g = f ∧
      g ≫ sY = X.fromSpecStalk x ≫ sX := by
  have hproper : ValuativeCriterion.Existence sY := by
    have h : UniversallyClosed sY := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let square : ValuativeCommSq sY := {
    R := X.presheaf.stalk x
    commRing := inferInstanceAs (CommRing (X.presheaf.stalk x))
    domain := inferInstanceAs (IsDomain (X.presheaf.stalk x))
    valuationRing := inferInstanceAs (ValuationRing (X.presheaf.stalk x))
    K := X.functionField
    field := inferInstanceAs (Field X.functionField)
    algebra := inferInstanceAs (Algebra (X.presheaf.stalk x) X.functionField)
    isFractionRing := inferInstanceAs (IsFractionRing (X.presheaf.stalk x) X.functionField)
    i₁ := f
    i₂ := X.fromSpecStalk x ≫ sX
    commSq := ⟨hf.trans
      ((congrArg (fun t => t ≫ sX) (specStalkFieldMap_fromSpecStalk X x)).symm.trans
        (Category.assoc _ _ _))⟩
  }
  letI : square.commSq.HasLift := hproper square
  exact ⟨square.commSq.lift, square.commSq.fac_left, square.commSq.fac_right⟩

end Ladic
