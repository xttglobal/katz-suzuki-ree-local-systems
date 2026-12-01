/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.GlobalConstantAbelianEtaleHOneEquiv
import Ladic.SheafHOneCoefficientFiberMap
import Ladic.AbelianTorsorCoefficientHomClass

/-! The global H1 restriction commutes with the original coefficient
morphism. Its torsor map is constructed, rather than inferred from a
coefficient-level diagram isomorphism. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{u})
  {F G : Sheaf (ProEt.topology X) Ab.{u+1}}
  (hF : Sheaf.IsConstant (ProEt.topology X)
    ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
  (hG : Sheaf.IsConstant (ProEt.topology X)
    ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj G))

def globalEtaleRestrictedConstantAbelianTorsorCoefficientHom
    (f : F ⟶ G) {P : AbelianSheafTorsor F} {Q : AbelianSheafTorsor G}
    (a : AbelianSheafTorsor.CoefficientHom f P Q) :
    AbelianSheafTorsor.CoefficientHom
      (((etaleToProetale X).sheafPushforwardContinuous Ab.{u+1}
        (smallEtaleTopology _) (ProEt.topology _)).map f)
      (globalEtaleRestrictedConstantAbelianTorsor X hF P)
      (globalEtaleRestrictedConstantAbelianTorsor X hG Q) where
  hom := ((etaleToProetale X).sheafPushforwardContinuous (Type (u+1))
    (smallEtaleTopology _) (ProEt.topology _)).map a.hom
  equivariant b p := a.equivariant b p

theorem globalConstantAbelianEtaleHOneRestriction_coefficient_naturality
    (f : F ⟶ G) (x : Sheaf.H.{u+1,u+1} F 1) :
    globalConstantAbelianEtaleHOneRestriction X hG (Sheaf.H.map f 1 x) =
      Sheaf.H.map
        (((etaleToProetale X).sheafPushforwardContinuous Ab.{u+1}
          (smallEtaleTopology _) (ProEt.topology _)).map f) 1
        (globalConstantAbelianEtaleHOneRestriction X hF x) := by
  exact (sheafH1TorsorClass_coefficient_map _ _ _
    (globalEtaleRestrictedConstantAbelianTorsorCoefficientHom X hF hG f
      (sheafHOneCoefficientFiberMap F G f x))).symm

end Ladic
