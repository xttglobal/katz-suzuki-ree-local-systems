/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleCohomologyPullback
public import Ladic.EllAdicScalarAction

/-! Inverse-image morphisms of the ell-adic coefficient sheaf. The map is
precomposition of continuous functions by the geometric fiber-product
projection, with the coefficient-universe isomorphism. -/

@[expose] public noncomputable section
universe u v
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Forget only multiplication from the continuous coefficient pullback. -/
def continuousCoefficientAbBaseChange (K : Type v) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K] :
    (sheafCompose (ProEt.topology Y) (forget₂ RingCat Ab.{max u v})).obj
        (coefficientRing Y K) ⟶
      ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{max u v}
        (ProEt.topology Y) (ProEt.topology X)).obj
          ((sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{max u v})).obj
            (coefficientRing X K)) where
  hom := Functor.whiskerRight (coefficientBaseChange f K).hom (forget₂ RingCat Ab.{max u v})

theorem continuousCoefficientAbBaseChange_scalar (K : Type v) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K] (a : K) :
    continuousCoefficientScalarAction Y K a ≫ continuousCoefficientAbBaseChange f K =
      continuousCoefficientAbBaseChange f K ≫
        ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{max u v}
          (ProEt.topology Y) (ProEt.topology X)).map
            (continuousCoefficientScalarAction X K a) := by
  ext U s
  change C(U.unop.left, K) at s
  apply ContinuousMap.ext
  intro x
  rfl

variable (p : ℕ) [Fact p.Prime]

/-- Lifted ell-adic coefficient pullback, through the canonical
continuous-coefficient identification. -/
def ellAdicBaseChange :
    (sheafCompose (ProEt.topology Y) AddCommGrpCat.uliftFunctor.{u+1}).obj
        (Y.ellAdicSheaf p) ⟶
      ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
        (ProEt.topology Y) (ProEt.topology X)).obj
          ((sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u+1}).obj
            (X.ellAdicSheaf p)) :=
  (ellAdicLiftCoefficientIso Y p).hom ≫
    continuousCoefficientAbBaseChange f (ULift.{u+1} ℤ_[p]) ≫
      ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
        (ProEt.topology Y) (ProEt.topology X)).map (ellAdicLiftCoefficientIso X p).inv

/-- The transpose of coefficient pullback under inverse image. -/
def ellAdicInverseImageMap :
    (proetaleAbInverseImage f).obj
      ((sheafCompose (ProEt.topology Y) AddCommGrpCat.uliftFunctor.{u+1}).obj
        (Y.ellAdicSheaf p)) ⟶
    (sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u+1}).obj
      (X.ellAdicSheaf p) :=
  ((proetaleAbInverseImageAdjunction f).homEquiv _ _).symm (ellAdicBaseChange f p)

theorem ellAdicInverseImageMap_transpose :
    (proetaleAbInverseImageAdjunction f).homEquiv _ _ (ellAdicInverseImageMap f p) =
      ellAdicBaseChange f p :=
  ((proetaleAbInverseImageAdjunction f).homEquiv _ _).apply_symm_apply _

end Ladic
