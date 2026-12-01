/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleBaseChangeComp
public import Ladic.CoefficientOpenPullback

@[expose] public section

/-! Coefficient direct and inverse image commute with composition.
Uniqueness of left adjoints then identifies successive extensions by zero.
No derived base-change assertion is involved. -/
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

noncomputable def largeCoefficientBaseChangeComp :
    largeCoefficientRing Z K ⟶
      ((proetaleBaseChange g ⋙ proetaleBaseChange f).sheafPushforwardContinuous
        RingCat.{u+1} (ProEt.topology Z) (ProEt.topology X)).obj (largeCoefficientRing X K) :=
  coefficientBaseChange g (ULift.{u+1} K) ≫
    ((proetaleBaseChange g).sheafPushforwardContinuous RingCat.{u+1}
      (ProEt.topology Z) (ProEt.topology Y)).map (coefficientBaseChange f (ULift.{u+1} K))
theorem largeCoefficientBaseChangeComp_compat :
    largeCoefficientBaseChangeComp K f g ≫
      (Functor.sheafPushforwardContinuousNatTrans (proetaleBaseChangeCompIso f g).hom
        RingCat.{u+1} (ProEt.topology Z) (ProEt.topology X)).app
          (largeCoefficientRing X K) = coefficientBaseChange (f ≫ g) (ULift.{u+1} K) := by
  ext U s
  apply ContinuousMap.ext
  intro x
  let s' : C(U.unop.left, ULift.{u+1} K) := s
  change s' ((pullback.fst U.unop.hom g).base.hom
    ((pullback.fst (pullback.snd U.unop.hom g) f).base.hom
      (((proetaleBaseChangeCompIso f g).hom.app U.unop).left.base.hom x))) =
    s' ((pullback.fst U.unop.hom (f ≫ g)).base.hom x)
  exact congrArg (fun a => s' (a.base.hom x))
    (proetaleBaseChangeCompIso_fst_fst f g U.unop)

noncomputable def largeCoefficientPushforwardCompIso :
    largeCoefficientPushforward K f ⋙ largeCoefficientPushforward K g ≅
      largeCoefficientPushforward K (f ≫ g) :=
  SheafOfModules.pushforwardComp (coefficientBaseChange g (ULift.{u+1} K))
    (coefficientBaseChange f (ULift.{u+1} K)) ≪≫
      SheafOfModules.pushforwardCongr₂ (largeCoefficientBaseChangeComp K f g)
        (proetaleBaseChangeCompIso f g) (largeCoefficientBaseChangeComp_compat K f g)

noncomputable def largeCoefficientPullbackCompIso :
    largeCoefficientPullback K g ⋙ largeCoefficientPullback K f ≅
      largeCoefficientPullback K (f ≫ g) :=
  Adjunction.leftAdjointUniq
    (((largeCoefficientPullbackAdjunction K g).comp
      (largeCoefficientPullbackAdjunction K f)).ofNatIsoRight
        (largeCoefficientPushforwardCompIso K f g))
    (largeCoefficientPullbackAdjunction K (f ≫ g))

noncomputable def largeCoefficientOpenExtensionCompIso
    [IsOpenImmersion f] [IsOpenImmersion g] :
    largeCoefficientOpenExtension K f ⋙ largeCoefficientOpenExtension K g ≅
      largeCoefficientOpenExtension K (f ≫ g) :=
  Adjunction.leftAdjointUniq
    (((largeCoefficientOpenExtensionPullbackAdjunction K f).comp
      (largeCoefficientOpenExtensionPullbackAdjunction K g)).ofNatIsoRight
        (largeCoefficientPullbackCompIso K f g))
    (largeCoefficientOpenExtensionPullbackAdjunction K (f ≫ g))
end Ladic
