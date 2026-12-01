/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientAbInjectives

/-! Integral coefficient rings require additive integer torsion-freeness,
not division. This proves the underlying-sheaf injective comparison for
continuous ℤℓ coefficients as well as characteristic-zero fields. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u v

theorem continuousMap_int_flat_of_torsionFree
    (X : Type u) [TopologicalSpace X] (L : Type v) [CommRing L]
    [Module.IsTorsionFree ℤ L] [TopologicalSpace L] [IsTopologicalRing L] :
    Module.Flat ℤ C(X, L) := by
  haveI : Module.IsTorsionFree ℤ C(X, L) :=
    Function.Injective.moduleIsTorsionFree
      (fun f : C(X, L) => (f : X → L)) ContinuousMap.coe_injective
      (fun _ _ => rfl)
  infer_instance

theorem torsionFreeCoefficientToSheaf_preservesInjectives
    (X : Scheme.{u}) (L : Type (u+1)) [CommRing L]
    [Module.IsTorsionFree ℤ L] [TopologicalSpace L] [IsTopologicalRing L] :
    (SheafOfModules.toSheaf.{u+1} (coefficientRing X L)).PreservesInjectiveObjects :=
  moduleToSheaf_preservesInjectives_of_int_flat
    (coefficientCommRingPresheaf X L) (coefficientRing X L).property
    (fun U => continuousMap_int_flat_of_torsionFree U.unop.left L)

theorem torsionFreeLargeCoefficientToSheaf_preservesInjectives
    (X : Scheme.{u}) (L : Type u) [CommRing L]
    [Module.IsTorsionFree ℤ L] [TopologicalSpace L] [IsTopologicalRing L] :
    (SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).PreservesInjectiveObjects := by
  letI : Module.IsTorsionFree ℤ (ULift.{u+1} L) :=
    Function.Injective.moduleIsTorsionFree
      (fun x : ULift.{u+1} L => x.down) ULift.down_injective (fun _ _ => rfl)
  exact torsionFreeCoefficientToSheaf_preservesInjectives X (ULift.{u+1} L)

end Ladic
