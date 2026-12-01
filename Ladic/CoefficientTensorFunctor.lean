/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientTensor
public import Ladic.SplitInvariantScalars
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public noncomputable section
open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {K : Type u} [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]

/-- Tensoring by a fixed coefficient sheaf, with the same universe
enlargement and sheafification as `coefficientTensor`. -/
def coefficientTensorRightFunctor (N : SheafOfModules.{u} (coefficientRing X K)) :
    SheafOfModules.{u} (coefficientRing X K) ⥤
      SheafOfModules.{u+1} (coefficientRing X (ULift.{u+1} K)) :=
  coefficientModuleLiftFunctor X K ⋙
    SheafOfModules.forget (coefficientRing X (ULift.{u+1} K)) ⋙
    tensorRight (C := PresheafOfModules.{u+1}
      (coefficientCommRingPresheaf X (ULift.{u+1} K) ⋙ forget₂ CommRingCat RingCat))
      (liftCoefficientModule N).val ⋙
    PresheafOfModules.sheafification
      (R := ⟨coefficientCommRingPresheaf X (ULift.{u+1} K) ⋙ forget₂ CommRingCat RingCat,
        (coefficientRing X (ULift.{u+1} K)).property⟩)
      (𝟙 (coefficientCommRingPresheaf X (ULift.{u+1} K) ⋙ forget₂ CommRingCat RingCat))

theorem coefficientTensorRightFunctor_obj
    (M N : SheafOfModules.{u} (coefficientRing X K)) :
    (coefficientTensorRightFunctor N).obj M = coefficientTensor M N := rfl

instance coefficientTensorRightFunctor_additive
    (N : SheafOfModules.{u} (coefficientRing X K)) :
    (coefficientTensorRightFunctor N).Additive := by
  let T := tensorRight (C := PresheafOfModules.{u+1}
    (coefficientCommRingPresheaf X (ULift.{u+1} K) ⋙ forget₂ CommRingCat RingCat))
    (liftCoefficientModule N).val
  let S := PresheafOfModules.sheafification
    (R := ⟨coefficientCommRingPresheaf X (ULift.{u+1} K) ⋙ forget₂ CommRingCat RingCat,
      (coefficientRing X (ULift.{u+1} K)).property⟩)
    (𝟙 (coefficientCommRingPresheaf X (ULift.{u+1} K) ⋙ forget₂ CommRingCat RingCat))
  letI : PreservesBinaryBiproducts T := preservesBinaryBiproducts_of_preservesBinaryCoproducts T
  letI : T.Additive := Functor.additive_of_preservesBinaryBiproducts T
  letI : PreservesBinaryBiproducts S := preservesBinaryBiproducts_of_preservesBinaryCoproducts S
  letI : S.Additive := Functor.additive_of_preservesBinaryBiproducts S
  change (coefficientModuleLiftFunctor X K ⋙
    SheafOfModules.forget (coefficientRing X (ULift.{u+1} K)) ⋙ T ⋙ S).Additive
  infer_instance

/-- The analogous additive functor with its left tensor factor fixed. -/
def coefficientTensorLeftFunctor (M : SheafOfModules.{u} (coefficientRing X K)) :
    SheafOfModules.{u} (coefficientRing X K) ⥤
      SheafOfModules.{u+1} (coefficientRing X (ULift.{u+1} K)) :=
  coefficientModuleLiftFunctor X K ⋙
    SheafOfModules.forget (coefficientRing X (ULift.{u+1} K)) ⋙
    tensorLeft (C := PresheafOfModules.{u+1}
      (coefficientCommRingPresheaf X (ULift.{u+1} K) ⋙ forget₂ CommRingCat RingCat))
      (liftCoefficientModule M).val ⋙
    PresheafOfModules.sheafification
      (R := ⟨coefficientCommRingPresheaf X (ULift.{u+1} K) ⋙ forget₂ CommRingCat RingCat,
        (coefficientRing X (ULift.{u+1} K)).property⟩)
      (𝟙 (coefficientCommRingPresheaf X (ULift.{u+1} K) ⋙ forget₂ CommRingCat RingCat))

theorem coefficientTensorLeftFunctor_obj
    (M N : SheafOfModules.{u} (coefficientRing X K)) :
    (coefficientTensorLeftFunctor M).obj N = coefficientTensor M N := rfl

instance coefficientTensorLeftFunctor_additive
    (M : SheafOfModules.{u} (coefficientRing X K)) :
    (coefficientTensorLeftFunctor M).Additive := by
  let T := tensorLeft (C := PresheafOfModules.{u+1}
    (coefficientCommRingPresheaf X (ULift.{u+1} K) ⋙ forget₂ CommRingCat RingCat))
    (liftCoefficientModule M).val
  let S := PresheafOfModules.sheafification
    (R := ⟨coefficientCommRingPresheaf X (ULift.{u+1} K) ⋙ forget₂ CommRingCat RingCat,
      (coefficientRing X (ULift.{u+1} K)).property⟩)
    (𝟙 (coefficientCommRingPresheaf X (ULift.{u+1} K) ⋙ forget₂ CommRingCat RingCat))
  letI : PreservesBinaryBiproducts T := preservesBinaryBiproducts_of_preservesBinaryCoproducts T
  letI : T.Additive := Functor.additive_of_preservesBinaryBiproducts T
  letI : PreservesBinaryBiproducts S := preservesBinaryBiproducts_of_preservesBinaryCoproducts S
  letI : S.Additive := Functor.additive_of_preservesBinaryBiproducts S
  change (coefficientModuleLiftFunctor X K ⋙
    SheafOfModules.forget (coefficientRing X (ULift.{u+1} K)) ⋙ T ⋙ S).Additive
  infer_instance

end Ladic
