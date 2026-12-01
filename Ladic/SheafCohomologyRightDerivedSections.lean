/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExtInjectiveResolutionComparison
public import Ladic.RightDerivedExactPostcomp
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{max u v}] {T : C} (hT : IsTerminal T)

instance sheafTerminalSections_additive :
    ((sheafSections J Ab.{max u v}).obj (op T)).Additive where
  map_add := by intros; rfl

/-- The constant integer sheaf represents additive evaluation at the
terminal site object. The component is the constant-sheaf adjunction
followed by evaluation of a homomorphism from ℤ on its generator. -/
def constantIntCoyonedaSectionsIso :
    preadditiveCoyoneda.obj
      (op ((constantSheaf J Ab.{max u v}).obj (AddCommGrpCat.of (ULift ℤ)))) ≅
        (sheafSections J Ab.{max u v}).obj (op T) :=
  NatIso.ofComponents (fun F =>
    (((constantSheafAdj J Ab.{max u v} hT).homAddEquiv _ F).trans
      (AddCommGrpCat.uliftZMultiplesAddEquiv _)).toAddCommGrpIso) (by
        intro F G f
        ext x
        change ((constantSheafAdj J Ab.{max u v} hT).homEquiv _ G (x ≫ f))
            (ULift.up (1 : ℤ)) =
          f.hom.app (op T)
            (((constantSheafAdj J Ab.{max u v} hT).homEquiv _ F x) (ULift.up (1 : ℤ)))
        rw [Adjunction.homEquiv_naturality_right]
        rfl)

variable [HasInjectiveResolutions (Sheaf J Ab.{max u v})]
  [HasExt.{max u v} (Sheaf J Ab.{max u v})]

/-- Mathlib's Ext-defined ordinary sheaf cohomology agrees in every
degree with the right-derived functor of terminal evaluation. Both sides
have their definitions; the comparison uses the Hom complex of an
injective resolution. -/
def sheafCohomologyRightDerivedSectionsAddEquiv
    (F : Sheaf J Ab.{max u v}) (n : ℕ) :
    F.H n ≃+
      ((((sheafSections J Ab.{max u v}).obj (op T)).rightDerived n).obj F) :=
  (extRightDerivedCoyonedaAddEquiv
    ((constantSheaf J Ab.{max u v}).obj (AddCommGrpCat.of (ULift ℤ))) F n).trans
      (((rightDerivedNatIso _ (constantIntCoyonedaSectionsIso J hT) n).app F).addCommGroupIsoToAddEquiv)

/-- The corresponding isomorphism of abelian groups, objectwise for
every coefficient sheaf and every cohomological degree. -/
def sheafCohomologyRightDerivedSectionsObjIso
    (F : Sheaf J Ab.{max u v}) (n : ℕ) :
    (Sheaf.functorH.{max u v, max u v} J n).obj F ≅
      ((((sheafSections J Ab.{max u v}).obj (op T)).rightDerived n).obj F) :=
  (sheafCohomologyRightDerivedSectionsAddEquiv J hT F n).toAddCommGrpIso

end Ladic
