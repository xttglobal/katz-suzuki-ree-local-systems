/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.GlobalConstantAbelianTorsorEtaleRestriction
import Ladic.ConstantAbelianEtaleHOneRestriction
import Ladic.SheafH1TorsorClass

/-! A map on the cohomology groups over every scheme, defined by the class of the
restricted torsor. Addition uses its unchanged pairing. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u})
  {F : Sheaf (ProEt.topology X) Ab.{u+1}}
  (hF : Sheaf.IsConstant (ProEt.topology X)
    ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))

def globalEtaleRestrictedConstantAbelianTorsorPairing
    {P Q T : AbelianSheafTorsor F} (b : AbelianSheafTorsor.Pairing P Q T) :
    AbelianSheafTorsor.Pairing (globalEtaleRestrictedConstantAbelianTorsor X hF P)
      (globalEtaleRestrictedConstantAbelianTorsor X hF Q)
      (globalEtaleRestrictedConstantAbelianTorsor X hF T) where
  app := b.app
  naturality f p q := b.naturality ((etaleToProetale X).op.map f) p q
  equivariant := b.equivariant

def globalConstantAbelianEtaleHOneRestriction (x : Sheaf.H.{u+1,u+1} F 1) :
    Sheaf.H.{u+1,u+1}
      (((etaleToProetale X).sheafPushforwardContinuous Ab.{u+1}
        (smallEtaleTopology _) (ProEt.topology _)).obj F) 1 :=
  sheafH1TorsorClass _ (globalEtaleRestrictedConstantAbelianTorsor X hF
    (proetaleH1FiberTorsor X F x))

def globalConstantAbelianEtaleHOneRestrictionClassHom (x : Sheaf.H.{u+1,u+1} F 1) :
    AbelianSheafTorsor.Hom
      (globalEtaleRestrictedConstantAbelianTorsor X hF
        (proetaleH1FiberTorsor X F x))
      (sheafH1FiberTorsor _ (globalConstantAbelianEtaleHOneRestriction X hF x)) :=
  sheafH1TorsorClassHom _ _

theorem globalConstantAbelianEtaleHOneRestriction_add (x y : Sheaf.H.{u+1,u+1} F 1) :
    globalConstantAbelianEtaleHOneRestriction X hF (x + y) =
      globalConstantAbelianEtaleHOneRestriction X hF x +
        globalConstantAbelianEtaleHOneRestriction X hF y :=
  sheafH1TorsorClass_pairing _
    (globalEtaleRestrictedConstantAbelianTorsorPairing X hF
      (proetaleH1TorsorAddPairing X F x y))

def globalConstantAbelianEtaleHOneRestrictionAddHom :
    Sheaf.H.{u+1,u+1} F 1 →+
      Sheaf.H.{u+1,u+1}
        (((etaleToProetale X).sheafPushforwardContinuous Ab.{u+1}
          (smallEtaleTopology _) (ProEt.topology _)).obj F) 1 :=
  AddMonoidHom.mk' (globalConstantAbelianEtaleHOneRestriction X hF)
    (globalConstantAbelianEtaleHOneRestriction_add X hF)

end Ladic
