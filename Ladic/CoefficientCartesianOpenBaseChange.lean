/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleCartesianRestriction
public import Ladic.CoefficientOpenPullback

@[expose] public section

/-! Open extension commutes with inverse image in a Cartesian scheme square. -/
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X Y V W : Scheme.{u}}
  (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]

noncomputable def largeCoefficientOpenRestrictionComposeIso (j : V ⟶ Y) [IsOpenImmersion j] :
    largeCoefficientOpenRestriction K j ≅
      SheafOfModules.pushforward.{u+1} (F := proetaleCompose j)
        (show largeCoefficientRing V K ⟶
          ((proetaleCompose j).sheafPushforwardContinuous RingCat.{u+1}
            (ProEt.topology V) (ProEt.topology Y)).obj (largeCoefficientRing Y K) from 𝟙 _) :=
  SheafOfModules.pushforwardComp (F := proetaleSliceInverse (ProEt.mk j))
    (G := Over.forget (ProEt.mk j)) (𝟙 _) (𝟙 _)

variable (g : W ⟶ V) (j' : W ⟶ X) (j : V ⟶ Y) (f : X ⟶ Y)
  [IsOpenImmersion j] [IsOpenImmersion j'] (h : IsPullback g j' j f)

noncomputable def largeCoefficientOpenRestrictionPushforwardIso :
    largeCoefficientPushforward K f ⋙ largeCoefficientOpenRestriction K j ≅
      largeCoefficientOpenRestriction K j' ⋙ largeCoefficientPushforward K g := by
  let Cj := proetaleCompose j
  let Cj' := proetaleCompose j'
  letI := Functor.isContinuous_comp Cj (proetaleBaseChange f)
    (ProEt.topology V) (ProEt.topology Y) (ProEt.topology X)
  letI := Functor.isContinuous_comp (proetaleBaseChange g) Cj'
    (ProEt.topology V) (ProEt.topology W) (ProEt.topology X)
  let φj : largeCoefficientRing V K ⟶
      (Cj.sheafPushforwardContinuous RingCat.{u+1}
        (ProEt.topology V) (ProEt.topology Y)).obj (largeCoefficientRing Y K) := 𝟙 _
  let φj' : largeCoefficientRing W K ⟶
      (Cj'.sheafPushforwardContinuous RingCat.{u+1}
        (ProEt.topology W) (ProEt.topology X)).obj (largeCoefficientRing X K) := 𝟙 _
  let δA := φj ≫ (Cj.sheafPushforwardContinuous RingCat.{u+1}
    (ProEt.topology V) (ProEt.topology Y)).map (coefficientBaseChange f (ULift.{u+1} K))
  let δB := coefficientBaseChange g (ULift.{u+1} K) ≫
    ((proetaleBaseChange g).sheafPushforwardContinuous RingCat.{u+1}
      (ProEt.topology V) (ProEt.topology W)).map φj'
  have hh : δA ≫ (Functor.sheafPushforwardContinuousNatTrans
      (proetaleCartesianRestrictionIso g j' j f h).hom RingCat.{u+1}
        (ProEt.topology V) (ProEt.topology X)).app (largeCoefficientRing X K) = δB := by
    ext A s
    apply ContinuousMap.ext
    intro x
    let s' : C(A.unop.left, ULift.{u+1} K) := s
    change s' ((pullback.fst (A.unop.hom ≫ j) f).base.hom
      ((proetaleCartesianRestrictionObjIso g j' j f h A.unop).hom.base.hom x)) =
        s' ((pullback.fst A.unop.hom g).base.hom x)
    exact congrArg (fun k : pullback A.unop.hom g ⟶ A.unop.left => s' (k.base.hom x))
      (proetaleCartesianRestrictionObjIso_fst g j' j f h A.unop)
  let e1 := Functor.isoWhiskerLeft (largeCoefficientPushforward K f)
    (largeCoefficientOpenRestrictionComposeIso K j)
  let e2 := SheafOfModules.pushforwardComp.{u+1} (F := Cj) (G := proetaleBaseChange f) φj
    (coefficientBaseChange f (ULift.{u+1} K))
  let e3 := SheafOfModules.pushforwardCongr₂.{u+1} (F := proetaleBaseChange g ⋙ Cj')
    (G := Cj ⋙ proetaleBaseChange f) (J := ProEt.topology V) (K := ProEt.topology X)
    (T := largeCoefficientRing V K) (S := largeCoefficientRing X K) (ψ := δB) δA (proetaleCartesianRestrictionIso g j' j f h) hh
  let e4 := (SheafOfModules.pushforwardComp.{u+1} (F := proetaleBaseChange g) (G := Cj')
    (coefficientBaseChange g (ULift.{u+1} K)) φj').symm
  let e5 := Functor.isoWhiskerRight (largeCoefficientOpenRestrictionComposeIso K j').symm
    (largeCoefficientPushforward K g)
  exact e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5

noncomputable def largeCoefficientOpenExtensionBaseChangeIso :
    largeCoefficientOpenExtension K j ⋙ largeCoefficientPullback K f ≅
      largeCoefficientPullback K g ⋙ largeCoefficientOpenExtension K j' :=
  Adjunction.leftAdjointUniq
    (((largeCoefficientOpenExtensionAdjunction K j).comp
      (largeCoefficientPullbackAdjunction K f)).ofNatIsoRight
        (largeCoefficientOpenRestrictionPushforwardIso K g j' j f h))
    ((largeCoefficientPullbackAdjunction K g).comp (largeCoefficientOpenExtensionAdjunction K j'))
end Ladic
