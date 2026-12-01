/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SheafCohomologyRepresentableSections
import Ladic.ExtInjectiveResolutionComparison
import Ladic.RightDerivedExactPostcomp

/-! The represented-object cohomology agrees in every degree with
right-derived evaluation at that object. This supplies the bridge from
Mathlib's Mayer-Vietoris H-prime to sections. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
universe v
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type v} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{v}]

instance nativeObjectSections_additive (U : C) :
    ((sheafSections J Ab.{v}).obj (op U)).Additive where
  map_add := by intros; rfl

def nativeAbelianRepresentableCoyonedaSectionsIso (U : C) :
    preadditiveCoyoneda.obj (op (freeAbelianRepresentableSheaf J U)) ≅
      (sheafSections J Ab.{v}).obj (op U) :=
  NatIso.ofComponents
    (fun F => (freeAbelianRepresentableHomAddEquiv J U F).toAddCommGrpIso)
    (by intro F G f; ext x; rfl)

variable [HasInjectiveResolutions (Sheaf J Ab.{v})]
  [HasExt.{v} (Sheaf J Ab.{v})]

def nativeRepresentableCohomologyDerivedSectionsAddEquiv
    (F : Sheaf J Ab.{v}) (U : C) (n : ℕ) :
    F.H' n U ≃+
      ((((sheafSections J Ab.{v}).obj (op U)).rightDerived n).obj F) :=
  (extRightDerivedCoyonedaAddEquiv (freeAbelianRepresentableSheaf J U) F n).trans
    (((rightDerivedNatIso _ (nativeAbelianRepresentableCoyonedaSectionsIso J U) n).app F).addCommGroupIsoToAddEquiv)

def nativeRepresentableCohomologyDerivedSectionsObjIso
    (F : Sheaf J Ab.{v}) (U : C) (n : ℕ) :
    F.H' n U ≅
      ((((sheafSections J Ab.{v}).obj (op U)).rightDerived n).obj F) :=
  (nativeRepresentableCohomologyDerivedSectionsAddEquiv J F U n).toAddCommGrpIso

end Ladic
