/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleGmTorsorCarrier
public import Ladic.EtaleModuleClassicalDescent

/-! Classicality of structural Gm torsor carriers, and faithful recovery of their
actions. The local orbit isomorphisms use regular units on covering schemes; no
assertion of local constancy or geometric Picard comparison is used. This supplies
the carrier/action part of the torsor comparison in Stacks 099X. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The canonical inverse-image counit recovers the torsor carrier. -/
theorem proetaleGmTorsor_carrier_counit_isIso (R : Type u) [CommRing R]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R)))) :
    IsIso ((Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
      (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)).counit.app P.carrier) :=
  (etaleInverseImage_counit_isIso_iff R _).mpr (proetaleGmTorsor_carrier_classical R P)

/-- Inverse image of the etale restriction recovers the original carrier. -/
def proetaleGmTorsorCarrierDescentIso (R : Type u) [CommRing R]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R)))) :
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).obj
      (((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u + 1))
        (smallEtaleTopology _) (ProEt.topology _)).obj P.carrier) ≅ P.carrier := by
  haveI := proetaleGmTorsor_carrier_counit_isIso R P
  exact asIso ((Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)).counit.app P.carrier)

/-- The torsor action is a morphism of the underlying set sheaves. -/
def proetaleGmTorsorAction {X : Scheme.{u}}
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X)) :
    proetaleStructuralUnitsSet X ⊗ P.carrier ⟶ P.carrier where
  hom := {
    app V := ↾fun p => P.act p.1 p.2
    naturality := by
      intro V W f
      apply ConcreteCategory.ext_apply
      intro p
      exact (P.act_naturality f p.1 p.2).symm }

/-- The etale restriction retains the action on the restricted group and
carrier. Direct image here is restriction of sheaves. -/
def etaleRestrictedGmTorsorAction (R : Type u) [CommRing R]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R)))) :
    ((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).obj
        (proetaleStructuralUnitsSet (Spec (.of R))) ⊗
    ((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).obj P.carrier ⟶
    ((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).obj P.carrier :=
  ((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u + 1))
    (smallEtaleTopology _) (ProEt.topology _)).map (proetaleGmTorsorAction P)

/-- Maps with the action's domain are recovered uniquely from their etale
restrictions. Thus the restricted action retains exactly the original action.
Local nonemptiness on the etale site is a separate descent assertion. -/
theorem proetaleGmTorsor_action_restriction_bijective (R : Type u) [CommRing R]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R)))) :
    Function.Bijective
      (((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u + 1))
        (smallEtaleTopology _) (ProEt.topology _)).map :
        (proetaleStructuralUnitsSet (Spec (.of R)) ⊗ P.carrier ⟶ P.carrier) → _) := by
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)
  haveI : IsIso (A.counit.app (proetaleStructuralUnitsSet (Spec (.of R)) ⊗ P.carrier)) :=
    etaleSetCounit_tensor_isIso R _ _ (proetaleStructuralUnitsSet_classical R)
      (proetaleGmTorsor_carrier_classical R P)
  exact map_bijective_of_counit_isIso A _ _

end Ladic
