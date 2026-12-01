/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ProetaleConstantAbelianTorsorClassical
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

theorem constantAbelianTorsor_etale_section_cover (R : Type u) [CommRing R]
    {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
    (P : AbelianSheafTorsor F) :
    ∃ (I : Type (u+1)) (U : I → (Spec (.of R)).Etale),
      (smallEtaleTopology _).CoversTop U ∧ ∀ i, Nonempty
        ((((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u+1))
          (smallEtaleTopology _) (ProEt.topology _)).obj P.carrier).obj.obj (op (U i))) := by
  let X := Spec (.of R)
  let L := (etaleToProetale X).sheafPullback (Type (u+1))
    (smallEtaleTopology X) (ProEt.topology X)
  letI : PreservesFiniteLimits L := etaleSetPullback_preservesFiniteLimits X
  let G := (etaleToProetale X).sheafPushforwardContinuous (Type (u+1))
    (smallEtaleTopology X) (ProEt.topology X)
  apply sheaf_section_cover_of_image L (G.obj P.carrier) P.carrier
    (constantAbelianTorsorCarrierEtaleDescentIso R hF P)
  let I := Σ V : X.ProEt, P.carrier.obj.obj (op V)
  refine ⟨I, fun i => i.1, ?_, fun i => ⟨i.2⟩⟩
  intro V
  apply (ProEt.topology X).superset_covering _ (P.locally_nonempty V)
  rintro W f ⟨p⟩
  exact ⟨⟨W, p⟩, ⟨𝟙 W⟩⟩

def etaleRestrictedConstantAbelianTorsor (R : Type u) [CommRing R]
    {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
    (P : AbelianSheafTorsor F) :
    AbelianSheafTorsor
      (((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous Ab.{u+1}
        (smallEtaleTopology _) (ProEt.topology _)).obj F) where
  carrier := ((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u+1))
    (smallEtaleTopology _) (ProEt.topology _)).obj P.carrier
  act a p := P.act a p
  zero_act p := P.zero_act p
  add_act a b p := P.add_act a b p
  act_naturality f a p := P.act_naturality ((etaleToProetale (Spec (.of R))).op.map f) a p
  existsUnique_act p q := P.existsUnique_act p q
  locally_nonempty V := by
    obtain ⟨I, U, hc, hs⟩ := constantAbelianTorsor_etale_section_cover R hF P
    apply (smallEtaleTopology (Spec (.of R))).superset_covering _ (hc V)
    rintro W f ⟨i, ⟨g⟩⟩
    obtain ⟨p⟩ := hs i
    let T := ((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u+1))
      (smallEtaleTopology _) (ProEt.topology _)).obj P.carrier
    exact ⟨T.obj.map g.op p⟩

end Ladic
