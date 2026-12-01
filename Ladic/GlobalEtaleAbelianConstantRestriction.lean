/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.EtaleAbelianConstantRestriction
import Ladic.GlobalEtaleInverseImageFullyFaithful

/-! Abelian constant coefficients under the original direct image for
every scheme. The underlying-set unit is supplied by the proved global
inverse-image theorem, while filtered Kan/forget compatibility is retained
from the construction. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem globalEtaleAbelianInverseImage_unit_isIso (X : Scheme.{u})
    (S : Sheaf (smallEtaleTopology X) Ab.{u+1}) :
    IsIso ((Functor.sheafAdjunctionContinuous (etaleToProetale X)
      Ab.{u+1} (smallEtaleTopology _) (ProEt.topology _)).unit.app S) := by
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale X)
    Ab.{u+1} (smallEtaleTopology X) (ProEt.topology X)
  letI : (ProEt.topology X).PreservesSheafification (forget Ab.{u+1}) :=
    abForgetSetPreservesSheafification (ProEt.topology X)
  letI := etaleToProetale_forgetAb_preservesLeftKanExtension X S.obj
  letI : IsIso ((Functor.sheafAdjunctionContinuous (etaleToProetale X)
      (Type (u+1)) (smallEtaleTopology X) (ProEt.topology X)).unit.app
      ((sheafCompose (smallEtaleTopology X) (forget Ab.{u+1})).obj S)) :=
    globalEtaleInverseImage_unit_isIso X _
  haveI (U : X.Etaleᵒᵖ) : IsIso
      (((sheafToPresheaf (smallEtaleTopology X) Ab.{u+1}).map
        (A.unit.app S)).app U) := by
    change IsIso ((A.unit.app S).hom.app U)
    have h := (sheafPullback_unit_map_isIso_iff (etaleToProetale X)
      (smallEtaleTopology X) (ProEt.topology X) (forget Ab.{u+1}) S U).mpr
      (by infer_instance)
    exact (isIso_iff_of_reflects_iso _ (forget Ab.{u+1})).mp h
  haveI : IsIso ((sheafToPresheaf (smallEtaleTopology X) Ab.{u+1}).map
      (A.unit.app S)) := NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso (A.unit.app S)
    (sheafToPresheaf (smallEtaleTopology X) Ab.{u+1})

def globalEtaleAbelianRestrictionConstantIso (X : Scheme.{u}) :
    constantSheaf (ProEt.topology X) Ab.{u+1} ⋙
      (etaleToProetale X).sheafPushforwardContinuous Ab.{u+1}
        (smallEtaleTopology _) (ProEt.topology _) ≅
      constantSheaf (smallEtaleTopology X) Ab.{u+1} := by
  let L := (etaleToProetale X).sheafPullback Ab.{u+1}
    (smallEtaleTopology X) (ProEt.topology X)
  let G := (etaleToProetale X).sheafPushforwardContinuous Ab.{u+1}
    (smallEtaleTopology X) (ProEt.topology X)
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale X) Ab.{u+1}
    (smallEtaleTopology X) (ProEt.topology X)
  haveI (S : Sheaf (smallEtaleTopology X) Ab.{u+1}) : IsIso (A.unit.app S) :=
    globalEtaleAbelianInverseImage_unit_isIso X S
  haveI : IsIso A.unit := NatIso.isIso_of_isIso_app _
  exact ((Functor.rightUnitor (constantSheaf (smallEtaleTopology X) Ab.{u+1})).symm ≪≫
    Functor.isoWhiskerLeft (constantSheaf (smallEtaleTopology X) Ab.{u+1})
      (asIso A.unit) ≪≫
    (Functor.associator (constantSheaf (smallEtaleTopology X) Ab.{u+1})
      L G).symm ≪≫
      Functor.isoWhiskerRight (etaleAbelianPullbackConstantIso X) G).symm

end Ladic
