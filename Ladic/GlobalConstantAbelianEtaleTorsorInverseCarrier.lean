/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.GlobalEtaleClassicalCartesian
import Ladic.GlobalConstantAbelianTorsorEtaleRestriction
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

abbrev globalEtaleRestrictedConstantAbelianGroup (X : Scheme.{u})
    (F : Sheaf (ProEt.topology X) Ab.{u+1}) :=
  ((etaleToProetale X).sheafPushforwardContinuous Ab.{u+1}
    (smallEtaleTopology _) (ProEt.topology _)).obj F

def globalConstantAbelianEtaleTorsorInverseCarrier (X : Scheme.{u})
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (Q : AbelianSheafTorsor (globalEtaleRestrictedConstantAbelianGroup X F)) :
    Sheaf (ProEt.topology X) (Type (u + 1)) :=
  ((etaleToProetale X).sheafPullback (Type (u + 1))
    (smallEtaleTopology _) (ProEt.topology _)).obj Q.carrier

theorem globalConstantAbelianEtaleTorsorInverseCarrier_classical (X : Scheme.{u})
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (Q : AbelianSheafTorsor (globalEtaleRestrictedConstantAbelianGroup X F)) :
    ((etaleToProetale X).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage
        (globalConstantAbelianEtaleTorsorInverseCarrier X hF Q) :=
  Functor.obj_mem_essImage _ Q.carrier

def globalConstantAbelianEtaleTorsorInverseUnitIso (X : Scheme.{u})
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (Q : AbelianSheafTorsor (globalEtaleRestrictedConstantAbelianGroup X F)) :
    Q.carrier ≅
      ((etaleToProetale X).sheafPushforwardContinuous (Type (u + 1))
        (smallEtaleTopology _) (ProEt.topology _)).obj (globalConstantAbelianEtaleTorsorInverseCarrier X hF Q) :=
  asIso ((Functor.sheafAdjunctionContinuous (etaleToProetale X)
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)).unit.app Q.carrier)

def globalConstantAbelianEtaleTorsorOnInverseCarrier (X : Scheme.{u})
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (Q : AbelianSheafTorsor (globalEtaleRestrictedConstantAbelianGroup X F)) :
    AbelianSheafTorsor (globalEtaleRestrictedConstantAbelianGroup X F) :=
  Q.transportCarrier (globalConstantAbelianEtaleTorsorInverseUnitIso X hF Q)

theorem globalConstantAbelianEtaleTorsorInverseCarrier_locally_nonempty (X : Scheme.{u})
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (Q : AbelianSheafTorsor (globalEtaleRestrictedConstantAbelianGroup X F)) :
    ∀ U, sheafSectionsSieve (globalConstantAbelianEtaleTorsorInverseCarrier X hF Q) U ∈
      ProEt.topology X U := by
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale X)
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)
  haveI := Functor.preservesEpimorphisms_of_adjunction A
  exact sheaf_inverseImage_locally_nonempty _ Q.carrier Q.locally_nonempty

theorem globalConstantAbelianEtaleTorsorInverseAction_existsUnique (X : Scheme.{u})
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (Q : AbelianSheafTorsor (globalEtaleRestrictedConstantAbelianGroup X F)) :
    ∃! m : ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F) ⊗
        globalConstantAbelianEtaleTorsorInverseCarrier X hF Q ⟶ globalConstantAbelianEtaleTorsorInverseCarrier X hF Q,
      ((etaleToProetale X).sheafPushforwardContinuous (Type (u + 1))
        (smallEtaleTopology _) (ProEt.topology _)).map m =
      (globalConstantAbelianEtaleTorsorOnInverseCarrier X hF Q).actionMap := by
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale X)
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)
  haveI : IsIso (A.counit.app (((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F) ⊗
      globalConstantAbelianEtaleTorsorInverseCarrier X hF Q)) :=
    globalEtaleSetCounit_tensor_isIso X _ _ (etaleClassical_of_isConstant _ _ hF)
      (globalConstantAbelianEtaleTorsorInverseCarrier_classical X hF Q)
  have hb := map_bijective_of_counit_isIso A
    (((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F) ⊗ globalConstantAbelianEtaleTorsorInverseCarrier X hF Q)
      (globalConstantAbelianEtaleTorsorInverseCarrier X hF Q)
  obtain ⟨m, hm⟩ := hb.2 (globalConstantAbelianEtaleTorsorOnInverseCarrier X hF Q).actionMap
  exact ⟨m, hm, fun n hn => hb.1 (hn.trans hm.symm)⟩

def globalConstantAbelianEtaleTorsorInverseAction (X : Scheme.{u})
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (Q : AbelianSheafTorsor (globalEtaleRestrictedConstantAbelianGroup X F)) :
    ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F) ⊗ globalConstantAbelianEtaleTorsorInverseCarrier X hF Q ⟶
      globalConstantAbelianEtaleTorsorInverseCarrier X hF Q :=
  (globalConstantAbelianEtaleTorsorInverseAction_existsUnique X hF Q).choose

theorem globalConstantAbelianEtaleTorsorInverseAction_restrict (X : Scheme.{u})
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (Q : AbelianSheafTorsor (globalEtaleRestrictedConstantAbelianGroup X F)) :
    ((etaleToProetale X).sheafPushforwardContinuous (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).map (globalConstantAbelianEtaleTorsorInverseAction X hF Q) =
      (globalConstantAbelianEtaleTorsorOnInverseCarrier X hF Q).actionMap :=
  (globalConstantAbelianEtaleTorsorInverseAction_existsUnique X hF Q).choose_spec.1

end Ladic
