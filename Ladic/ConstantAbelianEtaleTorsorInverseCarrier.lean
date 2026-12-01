/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ConstantAbelianTorsorEtaleRestriction
import Ladic.EtaleConstantSets
import Ladic.EtaleClassicalFiniteLimits
import Ladic.SheafTorsorCarrierTransport
import Ladic.TorsorHomRestriction
import Ladic.SheafInverseImageLocalNonempty

/-! Inverse-image torsor construction for the constant-underlying abelian group.
The action is recovered by canonical unit/counit Hom descent; all original Gm
proof steps are specialized to this same classical group. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

abbrev etaleRestrictedConstantAbelianGroup (R : Type u) [CommRing R]
    (F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}) :=
  ((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous Ab.{u+1}
    (smallEtaleTopology _) (ProEt.topology _)).obj F

def constantAbelianEtaleTorsorInverseCarrier (R : Type u) [CommRing R]
    {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
    (Q : AbelianSheafTorsor (etaleRestrictedConstantAbelianGroup R F)) :
    Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1)) :=
  ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
    (smallEtaleTopology _) (ProEt.topology _)).obj Q.carrier

theorem constantAbelianEtaleTorsorInverseCarrier_classical (R : Type u) [CommRing R]
    {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
    (Q : AbelianSheafTorsor (etaleRestrictedConstantAbelianGroup R F)) :
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage
        (constantAbelianEtaleTorsorInverseCarrier R hF Q) :=
  Functor.obj_mem_essImage _ Q.carrier

def constantAbelianEtaleTorsorInverseUnitIso (R : Type u) [CommRing R]
    {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
    (Q : AbelianSheafTorsor (etaleRestrictedConstantAbelianGroup R F)) :
    Q.carrier ≅
      ((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u + 1))
        (smallEtaleTopology _) (ProEt.topology _)).obj (constantAbelianEtaleTorsorInverseCarrier R hF Q) :=
  asIso ((Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)).unit.app Q.carrier)

def constantAbelianEtaleTorsorOnInverseCarrier (R : Type u) [CommRing R]
    {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
    (Q : AbelianSheafTorsor (etaleRestrictedConstantAbelianGroup R F)) :
    AbelianSheafTorsor (etaleRestrictedConstantAbelianGroup R F) :=
  Q.transportCarrier (constantAbelianEtaleTorsorInverseUnitIso R hF Q)

theorem constantAbelianEtaleTorsorInverseCarrier_locally_nonempty (R : Type u) [CommRing R]
    {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
    (Q : AbelianSheafTorsor (etaleRestrictedConstantAbelianGroup R F)) :
    ∀ U, sheafSectionsSieve (constantAbelianEtaleTorsorInverseCarrier R hF Q) U ∈
      ProEt.topology (Spec (.of R)) U := by
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)
  haveI := Functor.preservesEpimorphisms_of_adjunction A
  exact sheaf_inverseImage_locally_nonempty _ Q.carrier Q.locally_nonempty

theorem constantAbelianEtaleTorsorInverseAction_existsUnique (R : Type u) [CommRing R]
    {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
    (Q : AbelianSheafTorsor (etaleRestrictedConstantAbelianGroup R F)) :
    ∃! m : ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F) ⊗
        constantAbelianEtaleTorsorInverseCarrier R hF Q ⟶ constantAbelianEtaleTorsorInverseCarrier R hF Q,
      ((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u + 1))
        (smallEtaleTopology _) (ProEt.topology _)).map m =
      (constantAbelianEtaleTorsorOnInverseCarrier R hF Q).actionMap := by
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)
  haveI : IsIso (A.counit.app (((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F) ⊗
      constantAbelianEtaleTorsorInverseCarrier R hF Q)) :=
    etaleSetCounit_tensor_isIso R _ _ (etaleClassical_of_isConstant _ _ hF)
      (constantAbelianEtaleTorsorInverseCarrier_classical R hF Q)
  have hb := map_bijective_of_counit_isIso A
    (((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F) ⊗ constantAbelianEtaleTorsorInverseCarrier R hF Q)
      (constantAbelianEtaleTorsorInverseCarrier R hF Q)
  obtain ⟨m, hm⟩ := hb.2 (constantAbelianEtaleTorsorOnInverseCarrier R hF Q).actionMap
  exact ⟨m, hm, fun n hn => hb.1 (hn.trans hm.symm)⟩

def constantAbelianEtaleTorsorInverseAction (R : Type u) [CommRing R]
    {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
    (Q : AbelianSheafTorsor (etaleRestrictedConstantAbelianGroup R F)) :
    ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F) ⊗ constantAbelianEtaleTorsorInverseCarrier R hF Q ⟶
      constantAbelianEtaleTorsorInverseCarrier R hF Q :=
  (constantAbelianEtaleTorsorInverseAction_existsUnique R hF Q).choose

theorem constantAbelianEtaleTorsorInverseAction_restrict (R : Type u) [CommRing R]
    {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
    (Q : AbelianSheafTorsor (etaleRestrictedConstantAbelianGroup R F)) :
    ((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).map (constantAbelianEtaleTorsorInverseAction R hF Q) =
      (constantAbelianEtaleTorsorOnInverseCarrier R hF Q).actionMap :=
  (constantAbelianEtaleTorsorInverseAction_existsUnique R hF Q).choose_spec.1

end Ladic
