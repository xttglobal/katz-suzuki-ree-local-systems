/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SliceBaseChange

@[expose] public section
open CategoryTheory Limits
universe u₁ v₁ u₂ v₂ u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C : Type u₁} [Category.{v₁} C] [HasFiniteLimits C]
  {D : Type u₂} [Category.{v₂} D] [HasFiniteLimits D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {F : C ⥤ D} [PreservesFiniteLimits F] [F.IsContinuous J K]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)

/-- Restriction commutes with direct image along the induced slice functor. -/
noncomputable def pushforwardRestrictionIso (U : C) :
    SheafOfModules.pushforward.{v} φ ⋙ SheafOfModules.overFunctor S U ≅
      SheafOfModules.overFunctor R (F.obj U) ⋙
        SheafOfModules.pushforward.{v} (coefficientOver φ U) :=
  NatIso.ofComponents (fun M => (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W => Iso.refl _) (by intros; ext s; rfl)))
    (by intros; ext W s; rfl)

/-- The direct-image restriction square is the mate of the slice direct-image comparison. -/
theorem pushforwardRestrictionIso_unit (U : C)
    (M : SheafOfModules.{v} S) (N : SheafOfModules.{v} R)
    (h : M ⟶ (SheafOfModules.pushforward φ).obj N) :
    h ≫ (SheafOfModules.pushforward φ).map
      ((SheafOfModules.overPushforwardOverAdj (R := R) (F.obj U)).unit.app N) ≫
      (slicePushforwardBaseChangeIso φ U).hom.app (N.over (F.obj U)) =
    (SheafOfModules.overPushforwardOverAdj (R := S) U).unit.app M ≫
      (SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := S) U)).map
        (h.over U ≫ (pushforwardRestrictionIso φ U).hom.app N) := by
  ext V s
  change N.val.map (prodComparison F U V.unop).op
    (N.val.map ((Over.forgetAdjStar (F.obj U)).counit.app (F.obj V.unop)).op
      (h.val.app V s)) = h.val.app (Opposite.op (U ⨯ V.unop))
      (M.val.map ((Over.forgetAdjStar U).counit.app V.unop).op s)
  change (N.val.presheaf.map ((Over.forgetAdjStar (F.obj U)).counit.app (F.obj V.unop)).op ≫
    N.val.presheaf.map (prodComparison F U V.unop).op) (h.val.app V s) =
    h.val.app (Opposite.op (U ⨯ V.unop))
      (M.val.presheaf.map ((Over.forgetAdjStar U).counit.app V.unop).op s)
  rw [Over.forgetAdjStar_counit_app, Over.forgetAdjStar_counit_app,
    ← N.val.presheaf.map_comp, ← op_comp, prodComparison_snd]
  exact (PresheafOfModules.naturality_apply h.val
    (prod.snd : U ⨯ V.unop ⟶ V.unop).op s).symm

/-- The restriction/pullback isomorphism transports an adjoint morphism to its
restricted direct-image morphism. -/
theorem pullbackRestrictionIso_mate (U : C)
    [(SheafOfModules.pushforward.{v} φ).IsRightAdjoint]
    [(SheafOfModules.pushforward.{v} (coefficientOver φ U)).IsRightAdjoint]
    (M : SheafOfModules.{v} S) (N : SheafOfModules.{v} R)
    (g : (SheafOfModules.pullback φ).obj M ⟶ N) :
    g.over (F.obj U) = (pullbackRestrictionIso φ U).hom.app M ≫
      ((SheafOfModules.pullbackPushforwardAdjunction (coefficientOver φ U)).homEquiv _ _).symm
        (((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _ g).over U ≫
          (pushforwardRestrictionIso φ U).hom.app N) := by
  let A := SheafOfModules.pullbackPushforwardAdjunction.{v} φ
  let B := SheafOfModules.overPushforwardOverAdj (R := R) (F.obj U)
  let C := SheafOfModules.overPushforwardOverAdj (R := S) U
  let D := SheafOfModules.pullbackPushforwardAdjunction.{v} (coefficientOver φ U)
  let E := (A.comp B).ofNatIsoRight (slicePushforwardBaseChangeIso φ U)
  let h := A.homEquiv _ _ g
  let k := (D.homEquiv _ _).symm (h.over U ≫ (pushforwardRestrictionIso φ U).hom.app N)
  change g.over (F.obj U) = (Adjunction.leftAdjointUniq E (C.comp D)).hom.app M ≫ k
  apply (E.homEquiv _ _).injective
  rw [E.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app]
  change E.homEquiv _ _ (g.over (F.obj U)) = (C.comp D).homEquiv _ _ k
  have hb : B.homEquiv _ _ (g.over (F.obj U)) = g ≫ B.unit.app N := by
    rw [Adjunction.homEquiv_unit]
    exact (B.unit.naturality g).symm
  rw [show E = (A.comp B).ofNatIsoRight (slicePushforwardBaseChangeIso φ U) from rfl,
    Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
  change A.homEquiv _ _ (B.homEquiv _ _ (g.over (F.obj U))) ≫
    (slicePushforwardBaseChangeIso φ U).hom.app (N.over (F.obj U)) =
    C.homEquiv _ _ (D.homEquiv _ _ k)
  rw [hb, Adjunction.homEquiv_naturality_right]
  calc
    _ = C.homEquiv _ _ (h.over U ≫ (pushforwardRestrictionIso φ U).hom.app N) := by
      simpa only [h, A, B, C, Adjunction.homEquiv_unit, Category.assoc] using
        pushforwardRestrictionIso_unit φ U M N h
    _ = _ := congrArg (C.homEquiv _ _)
      (show h.over U ≫ (pushforwardRestrictionIso φ U).hom.app N = D.homEquiv _ _ k from
        (Equiv.apply_symm_apply _ _).symm)
end Ladic
