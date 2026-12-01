/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientOpenComposition
public import Ladic.RingedSitePullbackUnitComposition

/-! Canonical coefficient-line pullback commutes with the geometric
composition comparison. The underlying forward map is checked on continuous
sections using the fiber-product projections. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

theorem largeCoefficientUnitToPushforward_comp :
    SheafOfModules.unitToPushforwardObjUnit
        (coefficientBaseChange g (ULift.{u+1} K)) ≫
      (largeCoefficientPushforward K g).map
        (SheafOfModules.unitToPushforwardObjUnit
          (coefficientBaseChange f (ULift.{u+1} K))) ≫
      (largeCoefficientPushforwardCompIso K f g).hom.app
        (SheafOfModules.unit (largeCoefficientRing X K)) =
      SheafOfModules.unitToPushforwardObjUnit
        (coefficientBaseChange (f ≫ g) (ULift.{u+1} K)) := by
  ext U
  apply ContinuousMap.ext
  intro x
  let s' : C(U.unop.left, ULift.{u+1} K) := 1
  change s' ((pullback.fst U.unop.hom g).base.hom
    ((pullback.fst (pullback.snd U.unop.hom g) f).base.hom
      (((proetaleBaseChangeCompIso f g).hom.app U.unop).left.base.hom x))) =
    s' ((pullback.fst U.unop.hom (f ≫ g)).base.hom x)
  exact congrArg (fun a => s' (a.base.hom x))
    (proetaleBaseChangeCompIso_fst_fst f g U.unop)

theorem largeCoefficientPullbackUnitIso_comp :
    (largeCoefficientPullbackCompIso K f g).hom.app
        (SheafOfModules.unit (largeCoefficientRing Z K)) ≫
      (largeCoefficientPullbackUnitIso K (f ≫ g)).hom =
    (largeCoefficientPullback K f).map
        (largeCoefficientPullbackUnitIso K g).hom ≫
      (largeCoefficientPullbackUnitIso K f).hom := by
  letI : (SheafOfModules.pushforward.{u+1}
      (coefficientBaseChange f (ULift.{u+1} K))).IsRightAdjoint :=
    largeCoefficientPushforward_isRightAdjoint K f
  letI : (SheafOfModules.pushforward.{u+1}
      (coefficientBaseChange g (ULift.{u+1} K))).IsRightAdjoint :=
    largeCoefficientPushforward_isRightAdjoint K g
  letI : (SheafOfModules.pushforward.{u+1}
      (coefficientBaseChange (f ≫ g) (ULift.{u+1} K))).IsRightAdjoint :=
    largeCoefficientPushforward_isRightAdjoint K (f ≫ g)
  let e : SheafOfModules.pushforward.{u+1}
        (coefficientBaseChange f (ULift.{u+1} K)) ⋙
      SheafOfModules.pushforward.{u+1} (coefficientBaseChange g (ULift.{u+1} K)) ≅
      SheafOfModules.pushforward.{u+1} (coefficientBaseChange (f ≫ g) (ULift.{u+1} K)) :=
    largeCoefficientPushforwardCompIso K f g
  let a := ((SheafOfModules.pullbackPushforwardAdjunction.{u+1}
      (coefficientBaseChange g (ULift.{u+1} K))).comp
    (SheafOfModules.pullbackPushforwardAdjunction.{u+1}
      (coefficientBaseChange f (ULift.{u+1} K)))).ofNatIsoRight
      e
  apply (a.homEquiv _ _).injective
  change a.homEquiv _ _
      ((Adjunction.leftAdjointUniq a (SheafOfModules.pullbackPushforwardAdjunction.{u+1}
        (coefficientBaseChange (f ≫ g) (ULift.{u+1} K)))).hom.app
        (SheafOfModules.unit (coefficientRing Z (ULift.{u+1} K))) ≫
        SheafOfModules.pullbackObjUnitToUnit
          (coefficientBaseChange (f ≫ g) (ULift.{u+1} K))) =
    a.homEquiv _ _
      ((SheafOfModules.pullback.{u+1} (coefficientBaseChange f (ULift.{u+1} K))).map
        (SheafOfModules.pullbackObjUnitToUnit (coefficientBaseChange g (ULift.{u+1} K))) ≫
        SheafOfModules.pullbackObjUnitToUnit (coefficientBaseChange f (ULift.{u+1} K)))
  rw [adjunctionUniq_homEquiv_comp,
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit]
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
  change _ =
    (SheafOfModules.pullbackPushforwardAdjunction.{u+1}
      (coefficientBaseChange g (ULift.{u+1} K))).homEquiv _ _
      ((SheafOfModules.pullbackPushforwardAdjunction.{u+1}
        (coefficientBaseChange f (ULift.{u+1} K))).homEquiv _ _
        ((SheafOfModules.pullback.{u+1}
            (coefficientBaseChange f (ULift.{u+1} K))).map
            (SheafOfModules.pullbackObjUnitToUnit
              (coefficientBaseChange g (ULift.{u+1} K))) ≫
          SheafOfModules.pullbackObjUnitToUnit
            (coefficientBaseChange f (ULift.{u+1} K)))) ≫
      e.hom.app (SheafOfModules.unit (coefficientRing X (ULift.{u+1} K)))
  rw [Adjunction.homEquiv_naturality_left,
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit,
    Adjunction.homEquiv_naturality_right,
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit]
  exact (largeCoefficientUnitToPushforward_comp K f g).symm

end Ladic
