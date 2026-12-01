/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbTensorSheaf
public import Ladic.CoefficientSectionFlat
public import Ladic.CoefficientPullback
public import Ladic.CoefficientTensor
public import Mathlib.Algebra.Field.ULift

@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The underlying abelian sheaf of an injective sheaf of modules over the
continuous characteristic-zero coefficient ring is injective. The left
adjoint is constructed by tensoring pointwise over ℤ and sheafifying; its
monomorphism preservation follows from the proved section-ring flatness. -/
theorem coefficientToSheaf_preservesInjectives (X : Scheme.{u}) (L : Type (u + 1))
    [Field L] [CharZero L] [TopologicalSpace L] [IsTopologicalRing L] :
    (SheafOfModules.toSheaf.{u + 1} (coefficientRing X L)).PreservesInjectiveObjects := by
  exact moduleToSheaf_preservesInjectives_of_int_flat
    (coefficientCommRingPresheaf X L) (coefficientRing X L).property
    (fun U => continuousMap_int_flat U.unop.left L)

/-- The same injective-preservation theorem for the universe-raised
coefficient sheaves used by geometric inverse and direct image. -/
theorem largeCoefficientToSheaf_preservesInjectives (X : Scheme.{u}) (L : Type u)
    [Field L] [CharZero L] [TopologicalSpace L] [IsTopologicalRing L] :
    (SheafOfModules.toSheaf.{u + 1} (largeCoefficientRing X L)).PreservesInjectiveObjects := by
  letI : CharZero (ULift.{u + 1} L) :=
    { cast_injective := fun _ _ h =>
        (Nat.cast_injective (R := L)) (congrArg ULift.down h) }
  exact coefficientToSheaf_preservesInjectives X (ULift.{u + 1} L)

end Ladic
