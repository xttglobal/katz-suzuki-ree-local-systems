/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TensorLocalSections
public import Ladic.PullbackLocalLineAdjunct

@[expose] public section

/-! # The tensor comparison on a common trivializing object -/
open CategoryTheory MonoidalCategory Limits
universe u v₁ w₁ v₂ w₂
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C : Type v₁} [Category.{w₁} C] [HasFiniteLimits C]
  {D : Type v₂} [Category.{w₂} D] [HasFiniteLimits D]
  {F : C ⥤ D} [PreservesFiniteLimits F]
  {S : Cᵒᵖ ⥤ CommRingCat.{u}} {R : Dᵒᵖ ⥤ CommRingCat.{u}}
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} [F.IsContinuous J K]
  {hS : Presheaf.IsSheaf J (S ⋙ forget₂ CommRingCat RingCat)}
  {hR : Presheaf.IsSheaf K (R ⋙ forget₂ CommRingCat RingCat)}
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify K AddCommGrpCat.{u}]
  (φ : (⟨S ⋙ forget₂ _ _, hS⟩ : Sheaf J RingCat) ⟶
    (F.sheafPushforwardContinuous RingCat J K).obj ⟨R ⋙ forget₂ _ _, hR⟩)
  (U : C)
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
  [(K.over (F.obj U)).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (K.over (F.obj U)) AddCommGrpCat.{u}]
  [∀ (P : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{u}),
    (Over.forget U).op.HasPointwiseRightKanExtension P]
  [∀ (P : (Over (F.obj U))ᵒᵖ ⥤ AddCommGrpCat.{u}),
    (Over.forget (F.obj U)).op.HasPointwiseRightKanExtension P]

omit [HasFiniteLimits D] in
/-- Tensoring two coefficient-line adjoint equations gives the equation for
    the sheaf tensor and its canonical pairing. -/
theorem moduleTensorPushforwardPair_localLine
    {M N : SheafOfModules.{u} ⟨S ⋙ forget₂ _ _, hS⟩}
    {P Q : SheafOfModules.{u} ⟨R ⋙ forget₂ _ _, hR⟩}
    (a : M ⟶ (SheafOfModules.pushforward φ).obj P)
    (b : N ⟶ (SheafOfModules.pushforward φ).obj Q)
    (eM : M.over U ≅ SheafOfModules.unit _) (eN : N.over U ≅ SheafOfModules.unit _)
    (eP : P.over (F.obj U) ≅ SheafOfModules.unit _)
    (eQ : Q.over (F.obj U) ≅ SheafOfModules.unit _)
    (ha : a.over U ≫ (pushforwardRestrictionIso φ U).hom.app P ≫
      (SheafOfModules.pushforward (coefficientOver φ U)).map eP.hom =
        eM.hom ≫ SheafOfModules.unitToPushforwardObjUnit (coefficientOver φ U))
    (hb : b.over U ≫ (pushforwardRestrictionIso φ U).hom.app Q ≫
      (SheafOfModules.pushforward (coefficientOver φ U)).map eQ.hom =
        eN.hom ≫ SheafOfModules.unitToPushforwardObjUnit (coefficientOver φ U)) :
    (moduleTensorPushforwardPair φ a b).over U ≫
      (pushforwardRestrictionIso φ U).hom.app (moduleTensor P Q) ≫
        (SheafOfModules.pushforward (coefficientOver φ U)).map
          (moduleTensorLocalTrivialization (F.obj U) eP eQ).hom =
      (moduleTensorLocalTrivialization U eM eN).hom ≫
        SheafOfModules.unitToPushforwardObjUnit (coefficientOver φ U) := by
  apply moduleTensor_over_hom_ext U
  ext W : 1
  letI : CommRing (((Over.forget U).op ⋙ S ⋙ forget₂ CommRingCat RingCat).obj W) :=
    inferInstanceAs (CommRing (S.obj ((Over.forget U).op.obj W)))
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  have hma := ConcreteCategory.congr_hom (congrArg (fun g => g.val.app W) ha) m
  have hnb := ConcreteCategory.congr_hom (congrArg (fun g => g.val.app W) hb) n
  change eP.hom.val.app ((Over.post F).op.obj W)
      (a.val.app ((Over.forget U).op.obj W) m) =
    φ.hom.app ((Over.forget U).op.obj W) (eM.hom.val.app W m) at hma
  change eQ.hom.val.app ((Over.post F).op.obj W)
      (b.val.app ((Over.forget U).op.obj W) n) =
    φ.hom.app ((Over.forget U).op.obj W) (eN.hom.val.app W n) at hnb
  change (moduleTensorLocalTrivialization (F.obj U) eP eQ).hom.val.app ((Over.post F).op.obj W)
      ((moduleTensorPushforwardPair φ a b).val.app ((Over.forget U).op.obj W)
        ((moduleTensorUnit M N).app ((Over.forget U).op.obj W)
          (m ⊗ₜ[S.obj ((Over.forget U).op.obj W)] n))) =
    φ.hom.app ((Over.forget U).op.obj W)
      ((moduleTensorLocalTrivialization U eM eN).hom.val.app W
        ((moduleTensorUnit M N).app ((Over.forget U).op.obj W)
          (m ⊗ₜ[S.obj ((Over.forget U).op.obj W)] n)))
  rw [moduleTensorPushforwardPair_tmul, moduleTensorLocalTrivialization_tmul U eM eN]
  calc
    _ = @Mul.mul (R.obj (F.op.obj ((Over.forget U).op.obj W))) inferInstance
        (eP.hom.val.app ((Over.post F).op.obj W) (a.val.app ((Over.forget U).op.obj W) m))
        (eQ.hom.val.app ((Over.post F).op.obj W) (b.val.app ((Over.forget U).op.obj W) n)) :=
      moduleTensorLocalTrivialization_tmul (F.obj U) eP eQ ((Over.post F).op.obj W) _ _
    _ = _ := by
      rw [hma, hnb]
      exact (map_mul (φ.hom.app ((Over.forget U).op.obj W)).hom _ _).symm

variable [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]
  [(SheafOfModules.pushforward.{u} (coefficientOver φ U)).IsRightAdjoint]

/-- The canonical tensor inverse-image map is invertible wherever both factors
    have coefficient-line trivializations. -/
theorem moduleTensorPullbackComparison_over_isIso
    (M N : SheafOfModules.{u} ⟨S ⋙ forget₂ _ _, hS⟩)
    (eM : M.over U ≅ SheafOfModules.unit _) (eN : N.over U ≅ SheafOfModules.unit _) :
    IsIso ((moduleTensorPullbackComparison φ M N).over (F.obj U)) := by
  apply pullback_localLine_isIso φ U (moduleTensor M N) _
    (moduleTensorPullbackComparison φ M N)
    (moduleTensorLocalTrivialization U eM eN)
    (moduleTensorLocalTrivialization (F.obj U)
      (pullbackLocalLineIso φ U M eM) (pullbackLocalLineIso φ U N eN))
  change ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _
    (moduleTensorPullbackMap φ (𝟙 _) (𝟙 _))).over U ≫ _ = _
  rw [moduleTensorPullbackMap_adjunct]
  exact moduleTensorPushforwardPair_localLine φ U _ _ eM eN _ _
    (pullbackLocalLineIso_adjunct φ U M eM) (pullbackLocalLineIso_adjunct φ U N eN)
end Ladic
