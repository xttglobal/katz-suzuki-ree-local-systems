/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleTensorRestriction
public import Ladic.LocalLineRefinement
public import Ladic.CoefficientLiftLocal
public import Mathlib.CategoryTheory.Sites.LeftExact

@[expose] public section

/-! # Tensor products of lisse coefficient lines
The coefficient universe is enlarged before sheafification on the small
pro-étale site. Both factors are lifted by the fully faithful functor.
-/
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic

def continuousCommRingPresheaf (K : Type v) [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] : Scheme.{u}ᵒᵖ ⥤ CommRingCat.{max u v} where
  obj U := CommRingCat.of C(U.unop, K)
  map f := CommRingCat.ofHom {
    toFun := fun g => g.comp f.unop.base.hom
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

def coefficientCommRingPresheaf (X : Scheme.{u}) (K : Type v) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K] : X.ProEtᵒᵖ ⥤ CommRingCat.{max u v} :=
  (ProEt.forget X ⋙ Over.forget X).op ⋙ continuousCommRingPresheaf K

theorem coefficientCommRingPresheaf_forget (X : Scheme.{u}) (K : Type v) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K] :
    coefficientCommRingPresheaf X K ⋙ forget₂ CommRingCat RingCat =
      (coefficientRing X K).obj := rfl

variable {X : Scheme.{u}} {K : Type u} [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]

noncomputable def coefficientTensor
    (M N : SheafOfModules.{u} (coefficientRing X K)) :
    SheafOfModules.{u + 1} (coefficientRing X (ULift.{u + 1} K)) :=
  moduleTensor (R := coefficientCommRingPresheaf X (ULift.{u + 1} K))
    (hR := (coefficientRing X (ULift.{u + 1} K)).property)
    (liftCoefficientModule M) (liftCoefficientModule N)

noncomputable def coefficientTensorLocalLineIso
    (M N : SheafOfModules.{u} (coefficientRing X K)) (U : X.ProEt)
    (e : M.over U ≅ SheafOfModules.unit _) (f : N.over U ≅ SheafOfModules.unit _) :
    (coefficientTensor M N).over U ≅
      SheafOfModules.unit ((coefficientRing X (ULift.{u + 1} K)).over U) :=
  moduleTensorLocalTrivialization
    (R := coefficientCommRingPresheaf X (ULift.{u + 1} K))
    (hR := (coefficientRing X (ULift.{u + 1} K)).property) U
    (liftCoefficientModuleLocalLineIso M U e) (liftCoefficientModuleLocalLineIso N U f)

theorem coefficientTensor_isLisseOfRank_one
    (M N : SheafOfModules.{u} (coefficientRing X K))
    (hM : IsLisseOfRank M 1) (hN : IsLisseOfRank N 1) :
    IsLisseOfRank (coefficientTensor M N) 1 := by
  obtain ⟨I, U, hU, hM⟩ := hM
  obtain ⟨I', V, hV, hN⟩ := hN
  refine ⟨I × I', fun i => U i.1 ⨯ V i.2, coversTop_product hU hV, ?_⟩
  rintro ⟨i, j⟩
  obtain ⟨e⟩ := hM i
  obtain ⟨f⟩ := hN j
  exact ⟨coefficientTensorLocalLineIso M N _
    (localLineRefinementIso M prod.fst (e ≪≫ finiteFreeOneIso _))
    (localLineRefinementIso N prod.snd (f ≪≫ finiteFreeOneIso _)) ≪≫
      (finiteFreeOneIso _).symm⟩
end Ladic
