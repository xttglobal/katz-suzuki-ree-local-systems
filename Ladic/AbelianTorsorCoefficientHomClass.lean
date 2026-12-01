/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SheafHOneTorsorCoefficientClass

/-! Coefficient-equivariant torsor maps compute the same H1 coefficient
map, independently of the choice of fiber presentation. -/
noncomputable section
namespace Ladic
open CategoryTheory
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F G : Sheaf J Ab.{max u v}}

def AbelianSheafTorsor.CoefficientHom.precomp {f : F ⟶ G}
    {P P' : AbelianSheafTorsor F} {Q : AbelianSheafTorsor G}
    (a : AbelianSheafTorsor.CoefficientHom f P Q)
    (h : AbelianSheafTorsor.Hom P' P) :
    AbelianSheafTorsor.CoefficientHom f P' Q where
  hom := h.hom ≫ a.hom
  equivariant b p := (congrArg (a.hom.hom.app _) (h.equivariant b p)).trans
    (a.equivariant b (h.hom.hom.app _ p))

def AbelianSheafTorsor.CoefficientHom.postcomp {f : F ⟶ G}
    {P : AbelianSheafTorsor F} {Q Q' : AbelianSheafTorsor G}
    (a : AbelianSheafTorsor.CoefficientHom f P Q)
    (h : AbelianSheafTorsor.Hom Q Q') :
    AbelianSheafTorsor.CoefficientHom f P Q' where
  hom := a.hom ≫ h.hom
  equivariant b p := (congrArg (h.hom.hom.app _) (a.equivariant b p)).trans
    (h.equivariant (f.hom.app _ b) (a.hom.hom.app _ p))

theorem sheafH1TorsorClass_coefficient_map
    [EnoughInjectives (Sheaf J Ab.{max u v})]
    [HasExt.{max u v} (Sheaf J Ab.{max u v})]
    (f : F ⟶ G) (P : AbelianSheafTorsor F) (Q : AbelianSheafTorsor G)
    (a : AbelianSheafTorsor.CoefficientHom f P Q) :
    Sheaf.H.map f 1 (sheafH1TorsorClass F P) = sheafH1TorsorClass G Q :=
  sheafHOneFiberTorsor_coefficient_class_eq F G f _ _
    ((a.precomp (sheafH1TorsorClassHom F P).inv).postcomp
      (sheafH1TorsorClassHom G Q))

end Ladic
