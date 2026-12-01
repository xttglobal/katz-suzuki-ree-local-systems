/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ConstantAbelianTorsorEtaleRestriction
import Ladic.SheafH1TorsorClass

/-! A map on the cohomology groups, defined by the class of the
restricted torsor. Addition uses its unchanged pairing. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

instance constantEtaleAbHOne_isGrothendieckAbelian (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u+1} (Sheaf (smallEtaleTopology X) Ab.{u+1}) := by
  have : EssentiallySmall.{u+1} X.Etale := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall (smallEtaleTopology X) Ab.{u+1}

variable (R : Type u) [CommRing R]
  {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
  (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
    ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))

def etaleRestrictedConstantAbelianTorsorPairing
    {P Q T : AbelianSheafTorsor F} (b : AbelianSheafTorsor.Pairing P Q T) :
    AbelianSheafTorsor.Pairing (etaleRestrictedConstantAbelianTorsor R hF P)
      (etaleRestrictedConstantAbelianTorsor R hF Q)
      (etaleRestrictedConstantAbelianTorsor R hF T) where
  app := b.app
  naturality f p q := b.naturality ((etaleToProetale (Spec (.of R))).op.map f) p q
  equivariant := b.equivariant

def constantAbelianEtaleHOneRestriction (x : Sheaf.H.{u+1,u+1} F 1) :
    Sheaf.H.{u+1,u+1}
      (((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous Ab.{u+1}
        (smallEtaleTopology _) (ProEt.topology _)).obj F) 1 :=
  sheafH1TorsorClass _ (etaleRestrictedConstantAbelianTorsor R hF
    (proetaleH1FiberTorsor (Spec (.of R)) F x))

def constantAbelianEtaleHOneRestrictionClassHom (x : Sheaf.H.{u+1,u+1} F 1) :
    AbelianSheafTorsor.Hom
      (etaleRestrictedConstantAbelianTorsor R hF
        (proetaleH1FiberTorsor (Spec (.of R)) F x))
      (sheafH1FiberTorsor _ (constantAbelianEtaleHOneRestriction R hF x)) :=
  sheafH1TorsorClassHom _ _

theorem constantAbelianEtaleHOneRestriction_add (x y : Sheaf.H.{u+1,u+1} F 1) :
    constantAbelianEtaleHOneRestriction R hF (x + y) =
      constantAbelianEtaleHOneRestriction R hF x +
        constantAbelianEtaleHOneRestriction R hF y :=
  sheafH1TorsorClass_pairing _
    (etaleRestrictedConstantAbelianTorsorPairing R hF
      (proetaleH1TorsorAddPairing (Spec (.of R)) F x y))

def constantAbelianEtaleHOneRestrictionAddHom :
    Sheaf.H.{u+1,u+1} F 1 →+
      Sheaf.H.{u+1,u+1}
        (((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous Ab.{u+1}
          (smallEtaleTopology _) (ProEt.topology _)).obj F) 1 :=
  AddMonoidHom.mk' (constantAbelianEtaleHOneRestriction R hF)
    (constantAbelianEtaleHOneRestriction_add R hF)

end Ladic
