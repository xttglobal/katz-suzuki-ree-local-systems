/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientPullback
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over

@[expose] public section
open CategoryTheory Limits
universe u₁ v₁ u₂ v₂ u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C : Type u₁} [Category.{v₁} C] [HasFiniteLimits C]
  {D : Type u₂} [Category.{v₂} D] [HasFiniteLimits D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (F : C ⥤ D) [PreservesFiniteLimits F] [F.IsContinuous J K]

instance overPost_continuous (U : C) :
    (Over.post F).IsContinuous (J.over U) (K.over (F.obj U)) := by
  haveI : RepresentablyFlat (Over.post (X := U) F) := flat_of_preservesFiniteLimits _
  exact Functor.isContinuous_iff_coverPreserving.mpr
    ((CoverPreserving.of_isContinuous F J K).overPost U)

/-- The base-change functor commutes with products defining slice direct image. -/
noncomputable def overStarBaseChangeIso (U : C) :
    Over.star U ⋙ Over.post F ≅ F ⋙ Over.star (F.obj U) :=
  NatIso.ofComponents
    (fun V => Over.isoMk (PreservesLimitPair.iso F U V) (by
      simp))
    (fun g => by
      apply Over.OverMorphism.ext
      exact prodComparison_natural F (𝟙 U) g |>.trans (by simp))

variable {F} {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)

/-- The coefficient-ring map restricted to the induced slice functor. -/
noncomputable def coefficientOver (U : C) :
    S.over U ⟶ ((Over.post F).sheafPushforwardContinuous RingCat.{u}
      (J.over U) (K.over (F.obj U))).obj (R.over (F.obj U)) where
  hom := Functor.whiskerLeft (Over.forget U).op φ.hom

/-- Compatibility of the coefficient maps with the slice product comparison. -/
theorem coefficientOver_star (U : C) :
    letI := Functor.isContinuous_comp F (Over.star (F.obj U)) J K (K.over (F.obj U))
    letI := Functor.isContinuous_comp (Over.star U) (Over.post F) J (J.over U) (K.over (F.obj U))
    (φ ≫ (F.sheafPushforwardContinuous RingCat.{u} J K).map
      (SheafOfModules.pushforwardOver (R := R) (F.obj U))) ≫
      (Functor.sheafPushforwardContinuousNatTrans (overStarBaseChangeIso F U).hom
        RingCat.{u} J (K.over (F.obj U))).app (R.over (F.obj U)) =
    SheafOfModules.pushforwardOver (R := S) U ≫
      ((Over.star U).sheafPushforwardContinuous RingCat.{u} J (J.over U)).map
        (coefficientOver φ U) := by
  ext V r
  change (R.obj.map (prodComparison F U V.unop).op)
      (R.obj.map (prod.snd : F.obj U ⨯ F.obj V.unop ⟶ _).op (φ.hom.app V r)) =
    φ.hom.app (Opposite.op (U ⨯ V.unop))
      (S.obj.map (prod.snd : U ⨯ V.unop ⟶ _).op r)
  change (φ.hom.app V ≫ R.obj.map (prod.snd : F.obj U ⨯ F.obj V.unop ⟶ _).op ≫
      R.obj.map (prodComparison F U V.unop).op) r = _
  rw [← R.obj.map_comp, ← op_comp, prodComparison_snd]
  exact ConcreteCategory.congr_hom (φ.hom.naturality
    (prod.snd : U ⨯ V.unop ⟶ _).op).symm r
end Ladic

namespace Ladic
variable {C : Type u₁} [Category.{v₁} C] [HasFiniteLimits C]
  {D : Type u₂} [Category.{v₂} D] [HasFiniteLimits D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {F : C ⥤ D} [PreservesFiniteLimits F] [F.IsContinuous J K]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)

/-- The two direct-image routes from the slice over F(U) agree. -/
noncomputable def slicePushforwardBaseChangeIso (U : C) :
    SheafOfModules.pushforward.{v} (SheafOfModules.pushforwardOver (R := R) (F.obj U)) ⋙
      SheafOfModules.pushforward.{v} φ ≅
    SheafOfModules.pushforward.{v} (coefficientOver φ U) ⋙
      SheafOfModules.pushforward.{v} (SheafOfModules.pushforwardOver (R := S) U) := by
  letI := Functor.isContinuous_comp F (Over.star (F.obj U)) J K (K.over (F.obj U))
  letI := Functor.isContinuous_comp (Over.star U) (Over.post F) J (J.over U) (K.over (F.obj U))
  let δ₁ : S ⟶ ((F ⋙ Over.star (F.obj U)).sheafPushforwardContinuous RingCat.{u}
      J (K.over (F.obj U))).obj (R.over (F.obj U)) :=
    φ ≫ (F.sheafPushforwardContinuous RingCat.{u} J K).map
      (SheafOfModules.pushforwardOver (R := R) (F.obj U))
  let δ₂ : S ⟶ ((Over.star U ⋙ Over.post F).sheafPushforwardContinuous RingCat.{u}
      J (K.over (F.obj U))).obj (R.over (F.obj U)) :=
    SheafOfModules.pushforwardOver (R := S) U ≫
      ((Over.star U).sheafPushforwardContinuous RingCat.{u} J (J.over U)).map
        (coefficientOver φ U)
  let e : SheafOfModules.pushforward.{v} δ₁ ≅ SheafOfModules.pushforward.{v} δ₂ :=
    SheafOfModules.pushforwardCongr₂ (F := Over.star U ⋙ Over.post F)
      (G := F ⋙ Over.star (F.obj U)) δ₁
      (overStarBaseChangeIso F U) (coefficientOver_star φ U)
  exact SheafOfModules.pushforwardComp.{v} (F := F) (G := Over.star (F.obj U))
      φ (SheafOfModules.pushforwardOver (R := R) (F.obj U)) ≪≫ e ≪≫
    (SheafOfModules.pushforwardComp.{v} (F := Over.star U) (G := Over.post F)
      (SheafOfModules.pushforwardOver (R := S) U) (coefficientOver φ U)).symm

/-- Restriction to the base-changed covering object commutes with inverse image. -/
noncomputable def pullbackRestrictionIso (U : C)
    [(SheafOfModules.pushforward.{v} φ).IsRightAdjoint]
    [(SheafOfModules.pushforward.{v} (coefficientOver φ U)).IsRightAdjoint] :
    SheafOfModules.pullback.{v} φ ⋙ SheafOfModules.overFunctor.{v} R (F.obj U) ≅
      SheafOfModules.overFunctor.{v} S U ⋙ SheafOfModules.pullback.{v} (coefficientOver φ U) :=
  Adjunction.leftAdjointUniq
    (((SheafOfModules.pullbackPushforwardAdjunction φ).comp
      (SheafOfModules.overPushforwardOverAdj (R := R) (F.obj U))).ofNatIsoRight
        (slicePushforwardBaseChangeIso φ U))
    ((SheafOfModules.overPushforwardOverAdj (R := S) U).comp
      (SheafOfModules.pullbackPushforwardAdjunction (coefficientOver φ U)))
end Ladic

universe w
namespace Ladic
variable {C : Type u₁} [Category.{v₁} C] [HasFiniteLimits C]
  {D : Type u₂} [Category.{v₂} D] [HasFiniteLimits D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (F : C ⥤ D) [PreservesFiniteLimits F] [F.IsContinuous J K]

omit [HasFiniteLimits D] in
/-- A continuous finite-limit-preserving site functor carries covering
families of the final object to covering families. -/
theorem coversTop_baseChange {I : Type w} {U : I → C} (hU : J.CoversTop U) :
    K.CoversTop (fun i => F.obj (U i)) := by
  apply (K.coversTop_iff_of_isTerminal (F.obj (⊤_ C))
    (terminalIsTerminal.isTerminalObj F (⊤_ C)) (fun i => F.obj (U i))).mpr
  apply K.superset_covering _ ((CoverPreserving.of_isContinuous F J K).cover_preserve (hU (⊤_ C)))
  rw [Sieve.functorPushforward_le_iff_le_functorPullback]
  rintro V g ⟨i, ⟨h⟩⟩
  exact ⟨i, ⟨F.map h⟩⟩
end Ladic
