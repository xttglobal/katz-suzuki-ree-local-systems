/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.GlobalConstantAbelianTorsorClassical
import Ladic.GlobalEtaleInverseImageFullyFaithful
import Ladic.SheafSectionCover
import Ladic.EtaleModuleClassicalDescent

/-! Restriction retains the same abelian action. Its local nonemptiness
on the etale site follows from the canonical carrier Iso, faithful
inverse image, and the torsor's own covering of sections. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def globalConstantAbelianTorsorCarrierEtaleDescentIso (X : Scheme.{u})
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (P : AbelianSheafTorsor F) :
    ((etaleToProetale X).sheafPullback (Type (u+1))
      (smallEtaleTopology X) (ProEt.topology X)).obj
      (((etaleToProetale X).sheafPushforwardContinuous (Type (u+1))
        (smallEtaleTopology X) (ProEt.topology X)).obj P.carrier) ≅ P.carrier := by
  letI := globalConstantAbelianTorsor_carrier_counit_isIso hF P
  exact asIso ((Functor.sheafAdjunctionContinuous (etaleToProetale X)
    (Type (u+1)) (smallEtaleTopology X) (ProEt.topology X)).counit.app P.carrier)

theorem globalConstantAbelianTorsor_etale_section_cover (X : Scheme.{u})
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (P : AbelianSheafTorsor F) :
    ∃ (I : Type (u+1)) (U : I → X.Etale),
      (smallEtaleTopology _).CoversTop U ∧ ∀ i, Nonempty
        ((((etaleToProetale X).sheafPushforwardContinuous (Type (u+1))
          (smallEtaleTopology _) (ProEt.topology _)).obj P.carrier).obj.obj (op (U i))) := by
  let L := (etaleToProetale X).sheafPullback (Type (u+1))
    (smallEtaleTopology X) (ProEt.topology X)
  letI : PreservesFiniteLimits L := etaleSetPullback_preservesFiniteLimits X
  let G := (etaleToProetale X).sheafPushforwardContinuous (Type (u+1))
    (smallEtaleTopology X) (ProEt.topology X)
  apply sheaf_section_cover_of_image L (G.obj P.carrier) P.carrier
    (globalConstantAbelianTorsorCarrierEtaleDescentIso X hF P)
  let I := Σ V : X.ProEt, P.carrier.obj.obj (op V)
  refine ⟨I, fun i => i.1, ?_, fun i => ⟨i.2⟩⟩
  intro V
  apply (ProEt.topology X).superset_covering _ (P.locally_nonempty V)
  rintro W f ⟨p⟩
  exact ⟨⟨W, p⟩, ⟨𝟙 W⟩⟩

def globalEtaleRestrictedConstantAbelianTorsor (X : Scheme.{u})
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (P : AbelianSheafTorsor F) :
    AbelianSheafTorsor
      (((etaleToProetale X).sheafPushforwardContinuous Ab.{u+1}
        (smallEtaleTopology _) (ProEt.topology _)).obj F) where
  carrier := ((etaleToProetale X).sheafPushforwardContinuous (Type (u+1))
    (smallEtaleTopology _) (ProEt.topology _)).obj P.carrier
  act a p := P.act a p
  zero_act p := P.zero_act p
  add_act a b p := P.add_act a b p
  act_naturality f a p := P.act_naturality ((etaleToProetale X).op.map f) a p
  existsUnique_act p q := P.existsUnique_act p q
  locally_nonempty V := by
    obtain ⟨I, U, hc, hs⟩ := globalConstantAbelianTorsor_etale_section_cover X hF P
    apply (smallEtaleTopology X).superset_covering _ (hc V)
    rintro W f ⟨i, ⟨g⟩⟩
    obtain ⟨p⟩ := hs i
    let T := ((etaleToProetale X).sheafPushforwardContinuous (Type (u+1))
      (smallEtaleTopology _) (ProEt.topology _)).obj P.carrier
    exact ⟨T.obj.map g.op p⟩

end Ladic
