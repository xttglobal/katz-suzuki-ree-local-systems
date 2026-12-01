/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleConstantCoefficients
public import Ladic.CoefficientPullback

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (X : Scheme.{u}) (K : Type (u + 1)) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [DiscreteTopology K]

/-- The classical étale constant coefficient ring. -/
noncomputable abbrev etaleCoefficientRing : Sheaf (smallEtaleTopology X) RingCat.{u + 1} :=
  (constantSheaf (smallEtaleTopology X) RingCat.{u + 1}).obj (RingCat.of K)

/-- The ringed-site map is the adjoint of the already proved coefficient comparison. -/
noncomputable def etaleCoefficientMap :
    etaleCoefficientRing X K ⟶ (etaleRingPushforward X).obj (coefficientRing X K) :=
  (etaleRingAdjunction X).homEquiv _ _ (etaleDiscreteCoefficientIso X K).hom

theorem etaleCoefficientMap_transpose :
    ((etaleRingAdjunction X).homEquiv _ _).symm (etaleCoefficientMap X K) =
      (etaleDiscreteCoefficientIso X K).hom :=
  Equiv.symm_apply_apply _ _

noncomputable def etaleModulePushforward :
    SheafOfModules.{u + 1} (coefficientRing X K) ⥤
      SheafOfModules.{u + 1} (etaleCoefficientRing X K) :=
  SheafOfModules.pushforward (etaleCoefficientMap X K)

instance etaleModulePushforward_isRightAdjoint :
    (SheafOfModules.pushforward.{u + 1} (etaleCoefficientMap X K)).IsRightAdjoint := by
  haveI : (PresheafOfModules.pushforward.{u + 1} (etaleCoefficientMap X K).hom).IsRightAdjoint :=
    modulePresheafPushforward_isRightAdjoint.{0, u + 1, u, u + 1, u} _
  infer_instance

/-- Module-sheaf inverse image along the coefficient comparison. -/
noncomputable def etaleModulePullback :
    SheafOfModules.{u + 1} (etaleCoefficientRing X K) ⥤
      SheafOfModules.{u + 1} (coefficientRing X K) :=
  SheafOfModules.pullback (etaleCoefficientMap X K)

noncomputable def etaleModuleAdjunction :
    etaleModulePullback X K ⊣ etaleModulePushforward X K :=
  SheafOfModules.pullbackPushforwardAdjunction (etaleCoefficientMap X K)

noncomputable def etaleModulePullbackUnitIso :
    (etaleModulePullback X K).obj (SheafOfModules.unit (etaleCoefficientRing X K)) ≅
      SheafOfModules.unit (coefficientRing X K) :=
  asIso (SheafOfModules.pullbackObjUnitToUnit (etaleCoefficientMap X K))

end Ladic
