/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientPullback

/-! Identity inverse image for the small pro-etale site and continuous
coefficient module sheaves. The fiber-product projection is retained through
the coefficient-map compatibility proof. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable def proetaleBaseChangeIdentityIso (X : Scheme.{u}) :
    proetaleBaseChange (𝟙 X) ≅ 𝟭 X.ProEt :=
  NatIso.ofComponents (fun U => MorphismProperty.Over.isoMk
    (asIso (pullback.fst U.hom (𝟙 X))) (by
      change pullback.fst U.hom (𝟙 X) ≫ U.hom = pullback.snd U.hom (𝟙 X)
      simpa only [Category.comp_id] using
        (pullback.condition (f := U.hom) (g := 𝟙 X)))) (by
      intro U V f
      apply MorphismProperty.Over.Hom.ext
      change pullback.lift (pullback.fst U.hom (𝟙 X) ≫ f.left)
        (pullback.snd U.hom (𝟙 X)) _ ≫ pullback.fst V.hom (𝟙 X) = _
      exact pullback.lift_fst _ _ _)

theorem proetaleBaseChangeIdentityIso_inv_fst (X : Scheme.{u}) (U : X.ProEt) :
    ((proetaleBaseChangeIdentityIso X).inv.app U).left ≫
      pullback.fst U.hom (𝟙 X) = 𝟙 U.left := by
  change (asIso (pullback.fst U.hom (𝟙 X))).inv ≫
    (asIso (pullback.fst U.hom (𝟙 X))).hom = 𝟙 U.left
  exact Iso.inv_hom_id _

variable (X : Scheme.{u}) (L : Type u) [CommRing L]
  [TopologicalSpace L] [IsTopologicalRing L]

theorem largeCoefficientBaseChangeIdentity_compat :
    coefficientBaseChange (𝟙 X) (ULift.{u+1} L) ≫
      (Functor.sheafPushforwardContinuousNatTrans
        (proetaleBaseChangeIdentityIso X).inv RingCat.{u+1}
        (ProEt.topology X) (ProEt.topology X)).app (largeCoefficientRing X L) =
      𝟙 (largeCoefficientRing X L) := by
  ext U s
  apply ContinuousMap.ext
  intro x
  let s' : C(U.unop.left, ULift.{u+1} L) := s
  change s' ((pullback.fst U.unop.hom (𝟙 X)).base.hom
    (((proetaleBaseChangeIdentityIso X).inv.app U.unop).left.base.hom x)) = s' x
  exact congrArg (fun f : U.unop.left ⟶ U.unop.left => s' (f.base.hom x))
    (proetaleBaseChangeIdentityIso_inv_fst X U.unop)

noncomputable def largeCoefficientPushforwardIdentityIso :
    largeCoefficientPushforward L (𝟙 X) ≅
      𝟭 (SheafOfModules.{u+1} (largeCoefficientRing X L)) :=
  SheafOfModules.pushforwardCongr₂ (coefficientBaseChange (𝟙 X) (ULift.{u+1} L))
    (proetaleBaseChangeIdentityIso X).symm
    (largeCoefficientBaseChangeIdentity_compat X L) ≪≫
      SheafOfModules.pushforwardId (largeCoefficientRing X L)

noncomputable def largeCoefficientPullbackIdentityIso :
    largeCoefficientPullback L (𝟙 X) ≅
      𝟭 (SheafOfModules.{u+1} (largeCoefficientRing X L)) :=
  Adjunction.leftAdjointUniq
    ((largeCoefficientPullbackAdjunction L (𝟙 X)).ofNatIsoRight
      (largeCoefficientPushforwardIdentityIso X L)) Adjunction.id

end Ladic
