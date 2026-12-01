/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AbelianTorsorEtaleObjectRestriction
import Ladic.SpecEtaleObjectsCover
import Ladic.EtaleProetaleSliceCounitComparison
import Ladic.SheafSliceCounitCoverGluing

/-! Constant-coefficient abelian torsors are classical over every
scheme. The original counit is detected by the Spec-valued etale cover
and every local hypothesis is discharged by the affine theorem. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem globalConstantAbelianTorsor_carrier_counit_isIso {X : Scheme.{u}}
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (P : AbelianSheafTorsor F) :
    IsIso ((Functor.sheafAdjunctionContinuous (etaleToProetale X)
      (Type (u+1)) (smallEtaleTopology X) (ProEt.topology X)).counit.app P.carrier) := by
  apply sheafInverseImage_counit_isIso_of_sliceCover (etaleToProetale X)
    (Type (u+1)) (specEtaleObjectsCover X) (specEtaleObjectsCover_coversTop X)
  intro i
  let U := specEtaleObjectsCover X i
  have hU : U.left = Spec i.1 := i.2.property
  have hc := constantAbelianTorsorCarrier_counit_isIso_of_eqSpec
    U.left i.1 hU (constantAbelianTorsor_etaleObject_constant hF P U)
      (P.etaleObject U)
  haveI : IsIso ((Functor.sheafAdjunctionContinuous (etaleToProetale U.left)
      (Type (u+1)) (smallEtaleTopology U.left) (ProEt.topology U.left)).counit.app
      ((proetaleSliceSheafEquivalence ((etaleToProetale X).obj U)
        (Type (u+1))).functor.obj
        (((ProEt.topology X).overPullback (Type (u+1))
          ((etaleToProetale X).obj U)).obj P.carrier))) := by
    change IsIso ((Functor.sheafAdjunctionContinuous (etaleToProetale U.left)
      (Type (u+1)) (smallEtaleTopology U.left) (ProEt.topology U.left)).counit.app
        ((proetaleSetRestriction U.hom).obj P.carrier))
    simpa only [AbelianSheafTorsor.etaleObject_carrier] using hc
  exact etaleProetaleSlice_counit_isIso U
    (((ProEt.topology X).overPullback (Type (u+1))
      ((etaleToProetale X).obj U)).obj P.carrier)

theorem globalConstantAbelianTorsor_carrier_classical {X : Scheme.{u}}
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (P : AbelianSheafTorsor F) :
    ((etaleToProetale X).sheafPullback (Type (u+1))
      (smallEtaleTopology X) (ProEt.topology X)).essImage P.carrier := by
  letI := globalConstantAbelianTorsor_carrier_counit_isIso hF P
  exact (Functor.sheafAdjunctionContinuous (etaleToProetale X)
    (Type (u+1)) (smallEtaleTopology X) (ProEt.topology X)).mem_essImage_of_counit_isIso
      P.carrier

end Ladic
