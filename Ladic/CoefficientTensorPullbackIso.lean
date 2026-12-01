/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TensorPullbackLocal
public import Ladic.CoefficientTensorPullback
public import Ladic.ProetaleSlicePullback
public import Ladic.ModuleLocalIso

@[expose] public section

/-! # Tensor inverse image for lisse coefficient lines -/
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X Y : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (f : X ⟶ Y)

theorem coefficientTensorPullbackComparison_isIso
    (M N : SheafOfModules.{u} (coefficientRing Y K))
    (hM : IsLisseOfRank M 1) (hN : IsLisseOfRank N 1) :
    IsIso (coefficientTensorPullbackComparison K f M N) := by
  obtain ⟨I, U, hU, hM⟩ := hM
  obtain ⟨I', V, hV, hN⟩ := hN
  apply module_isIso_of_coversTop
    (coversTop_baseChange (proetaleBaseChange f) (coversTop_product hU hV))
  rintro ⟨i, j⟩
  obtain ⟨e⟩ := hM i
  obtain ⟨g⟩ := hN j
  letI : (SheafOfModules.pushforward.{u + 1}
      (coefficientBaseChange f (ULift.{u + 1} K))).IsRightAdjoint :=
    largeCoefficientPushforward_isRightAdjoint K f
  letI : (SheafOfModules.pushforward.{u + 1}
      (coefficientOver (coefficientBaseChange f (ULift.{u + 1} K)) (U i ⨯ V j))).IsRightAdjoint :=
    largeCoefficientOverPushforward_isRightAdjoint K f (U i ⨯ V j)
  change IsIso ((moduleTensorPullbackComparison
    (S := coefficientCommRingPresheaf Y (ULift.{u + 1} K))
    (R := coefficientCommRingPresheaf X (ULift.{u + 1} K))
    (hS := (largeCoefficientRing Y K).property) (hR := (largeCoefficientRing X K).property)
    (coefficientBaseChange f (ULift.{u + 1} K))
    (liftCoefficientModule M) (liftCoefficientModule N)).over _)
  exact moduleTensorPullbackComparison_over_isIso _ (U i ⨯ V j) _ _
    (liftCoefficientModuleLocalLineIso M _
      (localLineRefinementIso M prod.fst (e ≪≫ finiteFreeOneIso _)))
    (liftCoefficientModuleLocalLineIso N _
      (localLineRefinementIso N prod.snd (g ≪≫ finiteFreeOneIso _)))

noncomputable def coefficientTensorPullbackIso
    (M N : SheafOfModules.{u} (coefficientRing Y K))
    (hM : IsLisseOfRank M 1) (hN : IsLisseOfRank N 1) :
    (largeCoefficientPullback K f).obj (coefficientTensor M N) ≅
      moduleTensor (R := coefficientCommRingPresheaf X (ULift.{u + 1} K))
        (hR := (largeCoefficientRing X K).property)
        (pullbackLiftedCoefficientModule K f M) (pullbackLiftedCoefficientModule K f N) := by
  letI := coefficientTensorPullbackComparison_isIso K f M N hM hN
  exact asIso (coefficientTensorPullbackComparison K f M N)

theorem coefficientTensorPullbackMap_isIso
    {M N : SheafOfModules.{u} (coefficientRing Y K)}
    {P Q : SheafOfModules.{u} (coefficientRing X K)}
    (a : pullbackLiftedCoefficientModule K f M ⟶ liftCoefficientModule P)
    (b : pullbackLiftedCoefficientModule K f N ⟶ liftCoefficientModule Q)
    [IsIso a] [IsIso b] (hM : IsLisseOfRank M 1) (hN : IsLisseOfRank N 1) :
    IsIso (coefficientTensorPullbackMap K f a b) := by
  letI := coefficientTensorPullbackComparison_isIso K f M N hM hN
  change IsIso (coefficientTensorPullbackComparison K f M N ≫
    (moduleTensorIso (R := coefficientCommRingPresheaf X (ULift.{u + 1} K))
      (asIso a) (asIso b)).hom)
  infer_instance
end Ladic
