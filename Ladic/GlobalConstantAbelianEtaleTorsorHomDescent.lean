/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.GlobalConstantAbelianEtaleHOneRestriction
import Ladic.GlobalEtaleClassicalCartesian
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
variable (X : Scheme.{u})
  {F : Sheaf (ProEt.topology X) Ab.{u+1}}
  (hF : Sheaf.IsConstant (ProEt.topology X)
    ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))

def globalEtaleRestrictedConstantAbelianTorsorHom {P Q : AbelianSheafTorsor F}
    (h : AbelianSheafTorsor.Hom P Q) :
    AbelianSheafTorsor.Hom (globalEtaleRestrictedConstantAbelianTorsor X hF P)
      (globalEtaleRestrictedConstantAbelianTorsor X hF Q) where
  hom := ((etaleToProetale X).sheafPushforwardContinuous (Type (u+1))
    (smallEtaleTopology _) (ProEt.topology _)).map h.hom
  equivariant a p := h.equivariant a p

theorem globalConstantAbelianTorsorHom_exists_of_etale (P Q : AbelianSheafTorsor F)
    (h : AbelianSheafTorsor.Hom (globalEtaleRestrictedConstantAbelianTorsor X hF P)
      (globalEtaleRestrictedConstantAbelianTorsor X hF Q)) :
    ∃ k : AbelianSheafTorsor.Hom P Q,
      globalEtaleRestrictedConstantAbelianTorsorHom X hF k = h := by
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale X)
    (Type (u+1)) (smallEtaleTopology _) (ProEt.topology _)
  haveI : IsIso (A.counit.app P.carrier) :=
    (globalEtaleInverseImage_counit_isIso_iff X P.carrier).mpr
      (globalConstantAbelianTorsor_carrier_classical hF P)
  haveI : IsIso (A.counit.app
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F ⊗ P.carrier)) :=
    globalEtaleSetCounit_tensor_isIso X _ _
      (etaleClassical_of_isConstant _ _ hF)
      (globalConstantAbelianTorsor_carrier_classical hF P)
  obtain ⟨k, hk, _⟩ := torsorHom_existsUnique_of_restricted
    (etaleToProetale X) P Q
    (map_bijective_of_counit_isIso A P.carrier Q.carrier)
    (map_bijective_of_counit_isIso A
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F ⊗ P.carrier)
      Q.carrier).1 h.hom (fun U a p => h.equivariant a p)
  exact ⟨k, AbelianSheafTorsor.Hom.ext hk⟩

theorem globalConstantAbelianEtaleHOneRestriction_injective :
    Function.Injective (globalConstantAbelianEtaleHOneRestriction X hF) := by
  intro x y h
  obtain ⟨g⟩ := (sheafH1TorsorClass_eq_iff _ _ _).mp h
  obtain ⟨k, _⟩ := globalConstantAbelianTorsorHom_exists_of_etale X hF _ _ g
  exact proetaleH1FiberTorsor_class_eq_of_hom X F x y k

end Ladic
