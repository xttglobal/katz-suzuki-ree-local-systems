/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CharacterTensorProductMap
public import Ladic.CharacterSectionProductLiftedEvaluation
public import Ladic.TensorLocalSections
public import Ladic.ModuleLocalIso

/-! The section product identifies the sheaf tensor of two characters on
the same finite torsor with their product character. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
open scoped TensorProduct
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {U : X.ProEt} {G : Type u} [Group G] [Finite G]
  {K : Type u} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  (a : G →* Aut U) (χ ψ : G →* Kˣ)

local instance nativeCharacterTensorCoefficientRing (V : X.ProEtᵒᵖ) :
    CommRing ((coefficientCommRingPresheaf X (ULift.{u+1} K) ⋙
      forget₂ CommRingCat RingCat).obj V) :=
  inferInstanceAs (CommRing C(V.unop.left, ULift.{u+1} K))

local instance nativeCharacterTensorSliceCoefficientRing (W : (Over U)ᵒᵖ) :
    CommRing (((Over.forget U).op ⋙ coefficientCommRingPresheaf X (ULift.{u+1} K) ⋙
      forget₂ CommRingCat RingCat).obj W) :=
  inferInstanceAs (CommRing C(W.unop.left.left, ULift.{u+1} K))

theorem characterTensorProductHom_tmul (V : X.ProEtᵒᵖ)
    (s : (liftCoefficientModule (characterSheaf a χ)).val.obj V)
    (t : (liftCoefficientModule (characterSheaf a ψ)).val.obj V) :
    (characterTensorProductHom a χ ψ).val.app V
      ((moduleTensorUnit (R := coefficientCommRingPresheaf X (ULift.{u+1} K))
        (liftCoefficientModule (characterSheaf a χ))
        (liftCoefficientModule (characterSheaf a ψ))).app V
          (s ⊗ₜ[(coefficientCommRingPresheaf X (ULift.{u+1} K)).obj V] t)) =
      ULift.up (characterSectionProduct a χ ψ V.unop s.down t.down) := by
  let z : (PresheafOfModules.Monoidal.tensorObj
      (R := coefficientCommRingPresheaf X (ULift.{u+1} K))
      (liftCoefficientModule (characterSheaf a χ)).val
      (liftCoefficientModule (characterSheaf a ψ)).val).obj V :=
    s ⊗ₜ[(coefficientCommRingPresheaf X (ULift.{u+1} K)).obj V] t
  have h := congrArg (fun k :
      PresheafOfModules.Monoidal.tensorObj
        (R := coefficientCommRingPresheaf X (ULift.{u+1} K))
        (liftCoefficientModule (characterSheaf a χ)).val
        (liftCoefficientModule (characterSheaf a ψ)).val ⟶
        (liftCoefficientModule (characterSheaf a (χ * ψ))).val =>
      (k.app V).hom z) (characterTensorProductHom_unit a χ ψ)
  exact h

variable [IsIso (proetaleDeckMap a)]

theorem characterTensorProductHom_local_frame :
    (characterTensorProductHom a χ ψ).over U ≫
      (liftCoefficientModuleLocalLineIso (characterSheaf a (χ * ψ)) U
        (characterTrivialization a (χ * ψ))).hom =
      (coefficientTensorLocalLineIso (characterSheaf a χ) (characterSheaf a ψ) U
        (characterTrivialization a χ) (characterTrivialization a ψ)).hom := by
  apply moduleTensor_over_hom_ext
    (R := coefficientCommRingPresheaf X (ULift.{u+1} K)) U
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro s t
  change (liftCoefficientModuleLocalLineIso (characterSheaf a (χ * ψ)) U
      (characterTrivialization a (χ * ψ))).hom.val.app W
      ((characterTensorProductHom a χ ψ).val.app ((Over.forget U).op.obj W)
        ((moduleTensorUnit (R := coefficientCommRingPresheaf X (ULift.{u+1} K))
          (liftCoefficientModule (characterSheaf a χ))
          (liftCoefficientModule (characterSheaf a ψ))).app ((Over.forget U).op.obj W)
            (s ⊗ₜ[(coefficientCommRingPresheaf X (ULift.{u+1} K)).obj
              ((Over.forget U).op.obj W)] t))) = _
  have hp := characterTensorProductHom_tmul a χ ψ ((Over.forget U).op.obj W) s t
  have he := characterSectionProduct_liftedEvaluation a χ ψ W s t
  have ht := moduleTensorLocalTrivialization_tmul
    (R := coefficientCommRingPresheaf X (ULift.{u+1} K)) U
    (liftCoefficientModuleLocalLineIso _ U (characterTrivialization a χ))
    (liftCoefficientModuleLocalLineIso _ U (characterTrivialization a ψ)) W s t
  exact (congrArg ((liftCoefficientModuleLocalLineIso (characterSheaf a (χ * ψ)) U
    (characterTrivialization a (χ * ψ))).hom.val.app W) hp).trans (he.trans ht.symm)

theorem characterTensorProductHom_over_isIso :
    IsIso ((characterTensorProductHom a χ ψ).over U) := by
  let e := coefficientTensorLocalLineIso (characterSheaf a χ) (characterSheaf a ψ) U
    (characterTrivialization a χ) (characterTrivialization a ψ)
  let f := liftCoefficientModuleLocalLineIso (characterSheaf a (χ * ψ)) U
    (characterTrivialization a (χ * ψ))
  have h : (characterTensorProductHom a χ ψ).over U = (e ≪≫ f.symm).hom := by
    apply (cancel_mono f.hom).mp
    exact (characterTensorProductHom_local_frame a χ ψ).trans (by simp [e, f])
  rw [h]
  infer_instance

theorem characterTensorProductHom_isIso
    (hU : (ProEt.topology X).CoversTop (fun _ : Unit => U)) :
    IsIso (characterTensorProductHom a χ ψ) :=
  module_isIso_of_coversTop hU (characterTensorProductHom a χ ψ)
    (fun _ => characterTensorProductHom_over_isIso a χ ψ)

def characterTensorProductIso
    (hU : (ProEt.topology X).CoversTop (fun _ : Unit => U)) :
    coefficientTensor (characterSheaf a χ) (characterSheaf a ψ) ≅
      liftCoefficientModule (characterSheaf a (χ * ψ)) := by
  letI := characterTensorProductHom_isIso a χ ψ hU
  exact asIso (characterTensorProductHom a χ ψ)

end Ladic
