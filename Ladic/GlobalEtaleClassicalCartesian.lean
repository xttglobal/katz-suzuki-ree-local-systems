/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.GlobalEtaleInverseImageFullyFaithful
import Ladic.EtaleModuleClassicalDescent

/-! Global classicality is detected by the original counit and is stable
under the Cartesian product of set sheaves. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem globalEtaleInverseImage_counit_isIso_iff (X : Scheme.{u})
    (T : Sheaf (ProEt.topology X) (Type (u+1))) :
    IsIso ((Functor.sheafAdjunctionContinuous (etaleToProetale X)
      (Type (u+1)) (smallEtaleTopology X) (ProEt.topology X)).counit.app T) ↔
    ((etaleToProetale X).sheafPullback (Type (u+1))
      (smallEtaleTopology X) (ProEt.topology X)).essImage T :=
  Adjunction.isIso_counit_app_iff_mem_essImage _

theorem globalEtaleSetCounit_tensor_isIso (X : Scheme.{u})
    (T V : Sheaf (ProEt.topology X) (Type (u+1)))
    (hT : ((etaleToProetale X).sheafPullback (Type (u+1))
      (smallEtaleTopology X) (ProEt.topology X)).essImage T)
    (hV : ((etaleToProetale X).sheafPullback (Type (u+1))
      (smallEtaleTopology X) (ProEt.topology X)).essImage V) :
    IsIso ((Functor.sheafAdjunctionContinuous (etaleToProetale X)
      (Type (u+1)) (smallEtaleTopology X) (ProEt.topology X)).counit.app (T ⊗ V)) := by
  letI := (globalEtaleInverseImage_counit_isIso_iff X T).mpr hT
  letI := (globalEtaleInverseImage_counit_isIso_iff X V).mpr hV
  exact natTrans_isIso_at_tensor _ T V

end Ladic
