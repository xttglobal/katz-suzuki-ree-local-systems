/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ConstantAbelianEtaleHOneRestriction
import Ladic.TorsorHomRestriction
import Ladic.EtaleConstantSets
import Ladic.EtaleClassicalFiniteLimits

/-! Equivariant morphisms descend from the same restricted carriers.
Equivariance is detected on the classical action domain. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (R : Type u) [CommRing R]
  {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
  (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
    ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))

def etaleRestrictedConstantAbelianTorsorHom {P Q : AbelianSheafTorsor F}
    (h : AbelianSheafTorsor.Hom P Q) :
    AbelianSheafTorsor.Hom (etaleRestrictedConstantAbelianTorsor R hF P)
      (etaleRestrictedConstantAbelianTorsor R hF Q) where
  hom := ((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u+1))
    (smallEtaleTopology _) (ProEt.topology _)).map h.hom
  equivariant a p := h.equivariant a p

theorem constantAbelianTorsorHom_exists_of_etale (P Q : AbelianSheafTorsor F)
    (h : AbelianSheafTorsor.Hom (etaleRestrictedConstantAbelianTorsor R hF P)
      (etaleRestrictedConstantAbelianTorsor R hF Q)) :
    ∃ k : AbelianSheafTorsor.Hom P Q,
      etaleRestrictedConstantAbelianTorsorHom R hF k = h := by
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
    (Type (u+1)) (smallEtaleTopology _) (ProEt.topology _)
  haveI : IsIso (A.counit.app P.carrier) :=
    (etaleInverseImage_counit_isIso_iff R P.carrier).mpr
      (constantAbelianTorsor_carrier_classical R hF P)
  haveI : IsIso (A.counit.app
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F ⊗ P.carrier)) :=
    etaleSetCounit_tensor_isIso R _ _
      (etaleClassical_of_isConstant _ _ hF)
      (constantAbelianTorsor_carrier_classical R hF P)
  obtain ⟨k, hk, _⟩ := torsorHom_existsUnique_of_restricted
    (etaleToProetale (Spec (.of R))) P Q
    (map_bijective_of_counit_isIso A P.carrier Q.carrier)
    (map_bijective_of_counit_isIso A
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F ⊗ P.carrier)
      Q.carrier).1 h.hom (fun U a p => h.equivariant a p)
  exact ⟨k, AbelianSheafTorsor.Hom.ext hk⟩

theorem constantAbelianEtaleHOneRestriction_injective :
    Function.Injective (constantAbelianEtaleHOneRestriction R hF) := by
  intro x y h
  obtain ⟨g⟩ := (sheafH1TorsorClass_eq_iff _ _ _).mp h
  obtain ⟨k, _⟩ := constantAbelianTorsorHom_exists_of_etale R hF _ _ g
  exact proetaleH1FiberTorsor_class_eq_of_hom (Spec (.of R)) F x y k

end Ladic
