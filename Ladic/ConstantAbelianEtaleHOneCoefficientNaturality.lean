/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ConstantAbelianEtaleHOneEquiv
import Ladic.SheafHOneCoefficientFiberMap
import Ladic.AbelianTorsorCoefficientHomClass

/-! The affine H1 restriction commutes with the original coefficient
morphism. Its torsor map is constructed, rather than inferred from a
coefficient-level diagram isomorphism. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (R : Type u) [CommRing R]
  {F G : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
  (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
    ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
  (hG : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
    ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj G))

def etaleRestrictedConstantAbelianTorsorCoefficientHom
    (f : F ⟶ G) {P : AbelianSheafTorsor F} {Q : AbelianSheafTorsor G}
    (a : AbelianSheafTorsor.CoefficientHom f P Q) :
    AbelianSheafTorsor.CoefficientHom
      (((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous Ab.{u+1}
        (smallEtaleTopology _) (ProEt.topology _)).map f)
      (etaleRestrictedConstantAbelianTorsor R hF P)
      (etaleRestrictedConstantAbelianTorsor R hG Q) where
  hom := ((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u+1))
    (smallEtaleTopology _) (ProEt.topology _)).map a.hom
  equivariant b p := a.equivariant b p

theorem constantAbelianEtaleHOneRestriction_coefficient_naturality
    (f : F ⟶ G) (x : Sheaf.H.{u+1,u+1} F 1) :
    constantAbelianEtaleHOneRestriction R hG (Sheaf.H.map f 1 x) =
      Sheaf.H.map
        (((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous Ab.{u+1}
          (smallEtaleTopology _) (ProEt.topology _)).map f) 1
        (constantAbelianEtaleHOneRestriction R hF x) := by
  exact (sheafH1TorsorClass_coefficient_map _ _ _
    (etaleRestrictedConstantAbelianTorsorCoefficientHom R hF hG f
      (sheafHOneCoefficientFiberMap F G f x))).symm

end Ladic
