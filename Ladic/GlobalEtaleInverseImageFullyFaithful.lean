/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AdjunctionFullyFaithfulEquivalenceSquare
import Ladic.EtaleProetaleSliceCounitComparison
import Ladic.SpecEtaleObjectsCover
import Ladic.SheafSliceInverseImageUnit
import Ladic.EtaleInverseImageFullyFaithful

/-! The inverse-image unit is invertible over every scheme. The original
affine theorem is applied to Spec-valued etale objects, and slice-unit
compatibility and CoversTop detection discharge globalization. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def etaleInverseImageFullyFaithful_of_eqSpec
    (X : Scheme.{u}) (R : CommRingCat.{u}) (hX : X = Spec R) :
    ((etaleToProetale X).sheafPullback (Type (u+1))
      (smallEtaleTopology X) (ProEt.topology X)).FullyFaithful := by
  subst X
  exact etaleInverseImageFullyFaithful R

def etaleSliceInverseImageFullyFaithful_of_eqSpec {X : Scheme.{u}}
    (U : X.Etale) (R : CommRingCat.{u}) (hU : U.left = Spec R) :
    ((Over.post (etaleToProetale X)).sheafPullback (Type (u+1))
      ((smallEtaleTopology X).over U)
      ((ProEt.topology X).over ((etaleToProetale X).obj U))).FullyFaithful := by
  let h := etaleInverseImageFullyFaithful_of_eqSpec U.left R hU
  letI := h.full
  letI := h.faithful
  exact adjunctionLeftFullyFaithful_of_equivalenceSquare
    (etaleSliceSheafEquivalence U (Type (u+1)))
    (proetaleSliceSheafEquivalence ((etaleToProetale X).obj U) (Type (u+1)))
    (Functor.sheafAdjunctionContinuous (Over.post (etaleToProetale X))
      (Type (u+1)) ((smallEtaleTopology X).over U)
      ((ProEt.topology X).over ((etaleToProetale X).obj U)))
    (Functor.sheafAdjunctionContinuous (etaleToProetale U.left)
      (Type (u+1)) (smallEtaleTopology U.left) (ProEt.topology U.left))
    (etaleProetaleSliceDirectImageSquare U (Type (u+1)))

theorem globalEtaleInverseImage_unit_isIso (X : Scheme.{u})
    (S : Sheaf (smallEtaleTopology X) (Type (u+1))) :
    IsIso ((Functor.sheafAdjunctionContinuous (etaleToProetale X)
      (Type (u+1)) (smallEtaleTopology X) (ProEt.topology X)).unit.app S) := by
  apply sheafInverseImage_unit_isIso_of_sliceCover (etaleToProetale X)
    (Type (u+1)) (specEtaleObjectsCover X) (specEtaleObjectsCover_coversTop X)
  intro i
  let U := specEtaleObjectsCover X i
  let h := etaleSliceInverseImageFullyFaithful_of_eqSpec U i.1 i.2.property
  letI := h.full
  letI := h.faithful
  infer_instance

def globalEtaleInverseImageFullyFaithful (X : Scheme.{u}) :
    ((etaleToProetale X).sheafPullback (Type (u+1))
      (smallEtaleTopology X) (ProEt.topology X)).FullyFaithful := by
  let a := Functor.sheafAdjunctionContinuous (etaleToProetale X)
    (Type (u+1)) (smallEtaleTopology X) (ProEt.topology X)
  haveI (S : Sheaf (smallEtaleTopology X) (Type (u+1))) : IsIso (a.unit.app S) :=
    globalEtaleInverseImage_unit_isIso X S
  haveI : IsIso a.unit := NatIso.isIso_of_isIso_app _
  exact a.fullyFaithfulLOfIsIsoUnit

instance globalEtaleInverseImage_full (X : Scheme.{u}) :
    ((etaleToProetale X).sheafPullback (Type (u+1))
      (smallEtaleTopology X) (ProEt.topology X)).Full :=
  (globalEtaleInverseImageFullyFaithful X).full

instance globalEtaleInverseImage_faithful (X : Scheme.{u}) :
    ((etaleToProetale X).sheafPullback (Type (u+1))
      (smallEtaleTopology X) (ProEt.topology X)).Faithful :=
  (globalEtaleInverseImageFullyFaithful X).faithful

end Ladic
