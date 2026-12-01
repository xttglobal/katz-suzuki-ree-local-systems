/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ProetaleAbelianTorsorOrbit
import Ladic.EtaleClassicalLocallyConstant
import Ladic.EtaleInverseImageFullyFaithful

/-! A torsor under a constant underlying abelian-group sheaf has a
classical carrier over an affine base. Local sections are taken from the
torsor's own covering sieve, not supplied by the application. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem abelianTorsor_carrier_locallyConstant {X : Scheme.{u}}
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (P : AbelianSheafTorsor F) : IsProetaleLocallyConstant P.carrier := by
  let I := Σ U : X.ProEt, P.carrier.obj.obj (op U)
  refine ⟨I, fun i => i.1, ?_, fun i => ?_⟩
  · intro V
    apply (ProEt.topology X).superset_covering _ (P.locally_nonempty V)
    rintro W f ⟨p⟩
    exact ⟨⟨W, p⟩, ⟨𝟙 W⟩⟩
  · have hc : Sheaf.IsConstant (ProEt.topology i.1.left)
        ((proetaleSetRestriction i.1.hom).obj
          ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F)) :=
      proetaleSetRestriction_isConstant i.1.hom
        ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F) hF
    obtain ⟨A, ⟨e⟩⟩ := hc.mem_essImage
    exact Sheaf.isConstant_of_iso (ProEt.topology i.1.left)
      ((proetaleAbelianTorsorOrbitIso P i.1 i.2).symm ≪≫ e.symm)

theorem constantAbelianTorsor_carrier_classical (R : Type u) [CommRing R]
    {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
    (P : AbelianSheafTorsor F) :
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u+1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage P.carrier :=
  etaleClassical_of_proetaleLocallyConstant R P.carrier
    (abelianTorsor_carrier_locallyConstant hF P)

def constantAbelianTorsorCarrierEtaleDescentIso (R : Type u) [CommRing R]
    {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
    (P : AbelianSheafTorsor F) :
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u+1))
      (smallEtaleTopology _) (ProEt.topology _)).obj
      (((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u+1))
        (smallEtaleTopology _) (ProEt.topology _)).obj P.carrier) ≅ P.carrier := by
  letI := (etaleInverseImage_counit_isIso_iff R P.carrier).mpr
    (constantAbelianTorsor_carrier_classical R hF P)
  exact asIso ((Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
    (Type (u+1)) (smallEtaleTopology _) (ProEt.topology _)).counit.app P.carrier)

end Ladic
