/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleCohomologyPullback
public import Ladic.KummerSheafExact

/-! Pullback on the cohomology of the structural multiplicative group.
Its coefficient map comes from pullback of regular units along the
fiber-product projection; Picard groups do not enter. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Pullback of regular functions along the base-change projection. -/
def proetaleStructureBaseChange :
    proetaleStructureRing Y ⟶
      ((proetaleBaseChange f).sheafPushforwardContinuous CommRingCat.{u}
        (ProEt.topology Y) (ProEt.topology X)).obj (proetaleStructureRing X) where
  hom := Functor.whiskerRight (NatTrans.op (proetaleBaseChangeProjection f)) Scheme.Γ

/-- Pullback of units, with only the coefficient universe raised. -/
def proetaleGmBaseChange :
    largeProetaleMultiplicativeGroup Y ⟶
      ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
        (ProEt.topology Y) (ProEt.topology X)).obj (largeProetaleMultiplicativeGroup X) where
  hom := Functor.whiskerRight
    (Functor.whiskerRight (proetaleStructureBaseChange f).hom ringUnitsAdditiveFunctor.{u})
      AddCommGrpCat.uliftFunctor.{u+1,u}

/-- The coefficient map acts by the ring pullback on every unit. -/
theorem proetaleGmBaseChange_app (U : Y.ProEt) (a : Γ(U.left, ⊤)ˣ) :
    (proetaleGmBaseChange f).hom.app (op U) (ULift.up (Additive.ofMul a)) =
      ULift.up (Additive.ofMul
        (Units.map (pullback.fst U.hom f).appTop.hom.toMonoidHom a)) := rfl

/-- The structural Gm coefficient morphism out of inverse image. -/
def proetaleGmInverseImageMap :
    (proetaleAbInverseImage f).obj (largeProetaleMultiplicativeGroup Y) ⟶
      largeProetaleMultiplicativeGroup X :=
  ((proetaleAbInverseImageAdjunction f).homEquiv _ _).symm (proetaleGmBaseChange f)

theorem proetaleGmInverseImageMap_transpose :
    (proetaleAbInverseImageAdjunction f).homEquiv _ _ (proetaleGmInverseImageMap f) =
      proetaleGmBaseChange f :=
  ((proetaleAbInverseImageAdjunction f).homEquiv _ _).apply_symm_apply _

/-- The cross-site pullback in structural Gm cohomology, induced by
exact inverse image and the regular-unit coefficient morphism. -/
def proetaleGmCohomologyPullback (n : ℕ) :
    Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup Y) n →+
      Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) n :=
  (Sheaf.H.map.{u+1,u+1} (proetaleGmInverseImageMap f) n).comp
    (proetaleCohomologyPullback f (largeProetaleMultiplicativeGroup Y) n)

end Ladic
