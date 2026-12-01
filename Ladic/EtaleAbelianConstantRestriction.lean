/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ConstantAbelianUnderlyingSets
import Ladic.EtaleInverseImageFullyFaithful
import Ladic.SheafPullbackCoefficientUnit
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Colimits

/-! Canonical abelian inverse-image units and constant coefficients.
Filtered Kan extensions and underlying-set units are proved. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem etaleToProetale_forgetAb_preservesLeftKanExtension (X : Scheme.{u})
    (P : X.Etaleᵒᵖ ⥤ Ab.{u+1}) :
    (forget Ab.{u+1}).PreservesLeftKanExtension P (etaleToProetale X).op := by
  haveI : PreservesFilteredColimitsOfSize.{u,u+1} (forget Ab.{u+1}) :=
    preservesFilteredColimitsOfSize_of_univLE.{u+1,u+1} (forget Ab.{u+1})
  haveI : (forget Ab.{u+1}).PreservesPointwiseLeftKanExtension
      P (etaleToProetale X).op := by
    intro U
    haveI : IsFiltered (CostructuredArrow (etaleToProetale X).op U) := inferInstance
    haveI : PreservesColimit (CostructuredArrow.proj (etaleToProetale X).op U ⋙ P)
        (forget Ab.{u+1}) := inferInstance
    infer_instance
  infer_instance

theorem etaleAbelianInverseImage_unit_isIso (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) Ab.{u+1}) :
    IsIso ((Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
      Ab.{u+1} (smallEtaleTopology _) (ProEt.topology _)).unit.app S) := by
  let X := Spec (.of R)
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale X)
    Ab.{u+1} (smallEtaleTopology X) (ProEt.topology X)
  letI : (ProEt.topology X).PreservesSheafification (forget Ab.{u+1}) :=
    abForgetSetPreservesSheafification (ProEt.topology X)
  letI := etaleToProetale_forgetAb_preservesLeftKanExtension X S.obj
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

def etaleAbelianPullbackConstantIso (X : Scheme.{u}) :
    constantSheaf (smallEtaleTopology X) Ab.{u+1} ⋙
      (etaleToProetale X).sheafPullback Ab.{u+1}
        (smallEtaleTopology X) (ProEt.topology X) ≅
      constantSheaf (ProEt.topology X) Ab.{u+1} :=
  ((constantSheafAdj (smallEtaleTopology X) Ab.{u+1}
    (terminalIsTerminal (C := X.Etale))).comp
      (Functor.sheafAdjunctionContinuous (etaleToProetale X) Ab.{u+1}
        (smallEtaleTopology X) (ProEt.topology X))).leftAdjointUniq
    (constantSheafAdj (ProEt.topology X) Ab.{u+1}
      (isLimitOfHasTerminalOfPreservesLimit (etaleToProetale X)))

def etaleAbelianRestrictionConstantIso (R : Type u) [CommRing R] :
    constantSheaf (ProEt.topology (Spec (.of R))) Ab.{u+1} ⋙
      (etaleToProetale (Spec (.of R))).sheafPushforwardContinuous Ab.{u+1}
        (smallEtaleTopology _) (ProEt.topology _) ≅
      constantSheaf (smallEtaleTopology (Spec (.of R))) Ab.{u+1} := by
  let X := Spec (.of R)
  let L := (etaleToProetale X).sheafPullback Ab.{u+1}
    (smallEtaleTopology X) (ProEt.topology X)
  let G := (etaleToProetale X).sheafPushforwardContinuous Ab.{u+1}
    (smallEtaleTopology X) (ProEt.topology X)
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale X) Ab.{u+1}
    (smallEtaleTopology X) (ProEt.topology X)
  haveI (S : Sheaf (smallEtaleTopology X) Ab.{u+1}) : IsIso (A.unit.app S) :=
    etaleAbelianInverseImage_unit_isIso R S
  haveI : IsIso A.unit := NatIso.isIso_of_isIso_app _
  exact ((Functor.rightUnitor (constantSheaf (smallEtaleTopology X) Ab.{u+1})).symm ≪≫
    Functor.isoWhiskerLeft (constantSheaf (smallEtaleTopology X) Ab.{u+1})
      (asIso A.unit) ≪≫
    (Functor.associator (constantSheaf (smallEtaleTopology X) Ab.{u+1})
      L G).symm ≪≫
      Functor.isoWhiskerRight (etaleAbelianPullbackConstantIso X) G).symm

end Ladic
