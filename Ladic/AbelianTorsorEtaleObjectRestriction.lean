/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AbelianSheafTorsorSliceRestriction
import Ladic.AbelianSheafTorsorSiteEquivalence
import Ladic.ProetaleConstantAbelianTorsorClassical

/-! Restriction of the original torsor to an etale covering scheme. Both
its carrier and its constant coefficient are the restrictions. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def AbelianSheafTorsor.etaleObject {X : Scheme.{u}}
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (P : AbelianSheafTorsor F) (U : X.Etale) :
    AbelianSheafTorsor
      ((proetaleSliceSheafEquivalence ((etaleToProetale X).obj U) Ab.{u+1}).functor.obj
        (((ProEt.topology X).overPullback Ab.{u+1}
          ((etaleToProetale X).obj U)).obj F)) := by
  let e := (proetaleSliceEquivalence ((etaleToProetale X).obj U)).symm
  letI : e.functor.IsContinuous (ProEt.topology U.left)
      ((ProEt.topology X).over ((etaleToProetale X).obj U)) :=
    proetaleSliceInverse_continuous ((etaleToProetale X).obj U)
  letI : e.functor.IsDenseSubsite (ProEt.topology U.left)
      ((ProEt.topology X).over ((etaleToProetale X).obj U)) :=
    proetaleSliceInverse_dense ((etaleToProetale X).obj U)
  exact (P.over ((etaleToProetale X).obj U)).rebase
    (K := ProEt.topology U.left) e

theorem AbelianSheafTorsor.etaleObject_carrier {X : Scheme.{u}}
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (P : AbelianSheafTorsor F) (U : X.Etale) :
    (P.etaleObject U).carrier = (proetaleSetRestriction U.hom).obj P.carrier := rfl

theorem constantAbelianTorsor_etaleObject_constant {X : Scheme.{u}}
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (P : AbelianSheafTorsor F) (U : X.Etale) :
    Sheaf.IsConstant (ProEt.topology U.left)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology U.left)).obj
        ((proetaleSliceSheafEquivalence ((etaleToProetale X).obj U) Ab.{u+1}).functor.obj
          (((ProEt.topology X).overPullback Ab.{u+1}
            ((etaleToProetale X).obj U)).obj F))) := by
  change Sheaf.IsConstant (ProEt.topology U.left)
    ((proetaleSetRestriction U.hom).obj
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
  exact proetaleSetRestriction_isConstant U.hom _ hF

theorem constantAbelianTorsorCarrier_counit_isIso_of_eqSpec
    (X : Scheme.{u}) (R : CommRingCat.{u}) (hX : X = Spec R)
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (P : AbelianSheafTorsor F) :
    IsIso ((Functor.sheafAdjunctionContinuous (etaleToProetale X)
      (Type (u+1)) (smallEtaleTopology X) (ProEt.topology X)).counit.app P.carrier) := by
  subst X
  exact (etaleInverseImage_counit_isIso_iff R P.carrier).mpr
    (constantAbelianTorsor_carrier_classical R hF P)

end Ladic
