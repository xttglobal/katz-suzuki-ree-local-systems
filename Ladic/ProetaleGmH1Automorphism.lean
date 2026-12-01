/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleGmH1PullbackLaws
public import Mathlib.Algebra.Group.End

/-! Automorphisms act by the Ext-induced pullbacks in H¹(Gm). No affine
or properness hypothesis is used. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

def proetaleGmH1AutPullback {X Y : Scheme.{u}} (e : X ≅ Y) :
    Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup Y) 1 ≃+
      Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1 where
  toFun := proetaleGmCohomologyPullback e.hom 1
  invFun := proetaleGmCohomologyPullback e.inv 1
  left_inv x := (proetaleGmH1Pullback_comp e.inv e.hom x).symm.trans
    ((congrArg (fun f => proetaleGmCohomologyPullback f 1 x) e.inv_hom_id).trans
      (proetaleGmH1Pullback_id Y x))
  right_inv x := (proetaleGmH1Pullback_comp e.hom e.inv x).symm.trans
    ((congrArg (fun f => proetaleGmCohomologyPullback f 1 x) e.hom_inv_id).trans
      (proetaleGmH1Pullback_id X x))
  map_add' := (proetaleGmCohomologyPullback e.hom 1).map_add

theorem proetaleGmH1AutPullback_refl (X : Scheme.{u}) :
    proetaleGmH1AutPullback (Iso.refl X) = AddEquiv.refl _ := by
  apply AddEquiv.ext
  exact proetaleGmH1Pullback_id X

theorem proetaleGmH1AutPullback_trans {X Y Z : Scheme.{u}} (e : X ≅ Y) (d : Y ≅ Z) :
    proetaleGmH1AutPullback (e.trans d) =
      (proetaleGmH1AutPullback d).trans (proetaleGmH1AutPullback e) := by
  apply AddEquiv.ext
  exact proetaleGmH1Pullback_comp e.hom d.hom

/-- Pullback by the inverse gives the conventional left group action. -/
def proetaleGmH1AutAction (X : Scheme.{u}) :
    Aut X →* Multiplicative (AddAut (Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1)) where
  toFun e := Multiplicative.ofAdd (proetaleGmH1AutPullback e.symm)
  map_one' := proetaleGmH1AutPullback_refl X
  map_mul' e d := by
    apply AddEquiv.ext
    intro x
    exact proetaleGmH1Pullback_comp e.inv d.inv x

theorem proetaleGmH1AutAction_apply (X : Scheme.{u}) (e : Aut X)
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) :
    (proetaleGmH1AutAction X e).toAdd x = proetaleGmCohomologyPullback e.inv 1 x := rfl

end Ladic
