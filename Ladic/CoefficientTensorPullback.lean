/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleTensorPullback
public import Ladic.CoefficientTensor
public import Ladic.CoefficientPullback

@[expose] public section

/-! # coefficient inverse image of a tensor product -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X Y : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (f : X ⟶ Y)

/-- The canonical comparison; invertibility is. -/
noncomputable def coefficientTensorPullbackComparison
    (M N : SheafOfModules.{u} (coefficientRing Y K)) :
    (largeCoefficientPullback K f).obj (coefficientTensor M N) ⟶
      moduleTensor (R := coefficientCommRingPresheaf X (ULift.{u + 1} K))
        (hR := (largeCoefficientRing X K).property)
        (pullbackLiftedCoefficientModule K f M) (pullbackLiftedCoefficientModule K f N) := by
  letI : (SheafOfModules.pushforward.{u + 1}
      (coefficientBaseChange f (ULift.{u + 1} K))).IsRightAdjoint :=
    largeCoefficientPushforward_isRightAdjoint K f
  exact moduleTensorPullbackComparison
    (S := coefficientCommRingPresheaf Y (ULift.{u + 1} K))
    (R := coefficientCommRingPresheaf X (ULift.{u + 1} K))
    (hS := (largeCoefficientRing Y K).property) (hR := (largeCoefficientRing X K).property)
    (coefficientBaseChange f (ULift.{u + 1} K)) (liftCoefficientModule M) (liftCoefficientModule N)

/-- Tensor two maps from inverse images of original coefficient sheaves. -/
noncomputable def coefficientTensorPullbackMap
    {M N : SheafOfModules.{u} (coefficientRing Y K)}
    {P Q : SheafOfModules.{u} (coefficientRing X K)}
    (a : pullbackLiftedCoefficientModule K f M ⟶ liftCoefficientModule P)
    (b : pullbackLiftedCoefficientModule K f N ⟶ liftCoefficientModule Q) :
    (largeCoefficientPullback K f).obj (coefficientTensor M N) ⟶ coefficientTensor P Q :=
  coefficientTensorPullbackComparison K f M N ≫
    moduleTensorMap (R := coefficientCommRingPresheaf X (ULift.{u + 1} K)) a b
end Ladic
