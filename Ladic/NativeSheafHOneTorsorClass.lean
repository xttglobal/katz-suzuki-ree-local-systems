/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SheafH1TorsorUniqueClass

/-! Torsor class primitives in the same original Ext cohomology. Only
the proved unique-class construction is used. This proof environment is
compatible with the original module-frame pairing API. -/
noncomputable section
namespace Ladic
open CategoryTheory
set_option autoImplicit false
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [EnoughInjectives (Sheaf J Ab.{max u v})]
  [HasExt.{max u v} (Sheaf J Ab.{max u v})]
  (F : Sheaf J Ab.{max u v})

def nativeSheafHOneTorsorClass (P : AbelianSheafTorsor F) :
    Sheaf.H.{max u v,max u v} F 1 :=
  (sheafH1FiberTorsor_existsUnique_class F P).choose

def nativeSheafHOneTorsorClassHom (P : AbelianSheafTorsor F) :
    AbelianSheafTorsor.Hom P (sheafH1FiberTorsor F (nativeSheafHOneTorsorClass F P)) :=
  Classical.choice (sheafH1FiberTorsor_existsUnique_class F P).choose_spec.1

theorem nativeSheafHOneTorsorClass_eq_of_hom
    (P : AbelianSheafTorsor F) (x : Sheaf.H.{max u v,max u v} F 1)
    (h : AbelianSheafTorsor.Hom P (sheafH1FiberTorsor F x)) :
    nativeSheafHOneTorsorClass F P = x :=
  sheafH1FiberTorsor_class_eq_of_hom F _ _
    ((nativeSheafHOneTorsorClassHom F P).inv.comp h)

theorem nativeSheafHOneTorsorClass_eq_of_equivariant
    {P Q : AbelianSheafTorsor F} (h : AbelianSheafTorsor.Hom P Q) :
    nativeSheafHOneTorsorClass F P = nativeSheafHOneTorsorClass F Q :=
  nativeSheafHOneTorsorClass_eq_of_hom F _ _
    (h.comp (nativeSheafHOneTorsorClassHom F Q))

end Ladic
