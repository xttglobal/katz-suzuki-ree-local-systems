/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleSheafGrothendieck
public import Ladic.RightDerivedAdditive

@[expose] public section

/-! Higher direct image without the open-pullback and localization dependency. -/
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X Y : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (f : X ⟶ Y)

instance largeCoefficientPushforward_additive : (largeCoefficientPushforward K f).Additive where
  map_add := by intros; ext U s; rfl

noncomputable instance largeCoefficientPushforward_preservesFiniteLimits :
    PreservesFiniteLimits (largeCoefficientPushforward K f) := by
  infer_instance

noncomputable def largeCoefficientHigherDirectImage (n : ℕ) :
    SheafOfModules.{u+1} (largeCoefficientRing X K) ⥤
      SheafOfModules.{u+1} (largeCoefficientRing Y K) :=
  (largeCoefficientPushforward K f).rightDerived n

instance largeCoefficientHigherDirectImage_additive (n : ℕ) :
    (largeCoefficientHigherDirectImage K f n).Additive := by
  unfold largeCoefficientHigherDirectImage
  infer_instance

noncomputable def largeCoefficientHigherDirectImageZeroIso :
    largeCoefficientHigherDirectImage K f 0 ≅ largeCoefficientPushforward K f :=
  (largeCoefficientPushforward K f).rightDerivedZeroIsoSelf

theorem largeCoefficientHigherDirectImage_injective_isZero
    (M : SheafOfModules.{u+1} (largeCoefficientRing X K)) [Injective M] (n : ℕ) :
    IsZero ((largeCoefficientHigherDirectImage K f (n+1)).obj M) :=
  (largeCoefficientPushforward K f).isZero_rightDerived_obj_injective_succ n M

noncomputable def largeCoefficientHigherDirectImageResolutionIso
    {M : SheafOfModules.{u+1} (largeCoefficientRing X K)} (I : InjectiveResolution M) (n : ℕ) :
    (largeCoefficientHigherDirectImage K f n).obj M ≅
      (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).obj
        (((largeCoefficientPushforward K f).mapHomologicalComplex _).obj I.cocomplex) :=
  I.isoRightDerivedObj (largeCoefficientPushforward K f) n

end Ladic
