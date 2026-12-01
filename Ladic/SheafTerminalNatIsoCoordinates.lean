/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SheafCohomologyRightDerivedSectionsNaturality

/-! Terminal comparison coordinates computed from the accepted NatIso,
on an abstract site. Its resolution construction stays behind the named
comparison while naturality is categorical. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite
universe u v
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{max u v}] {T : C} (hT : IsTerminal T)
  [HasInjectiveResolutions (Sheaf J Ab.{max u v})]
  [HasExt.{max u v} (Sheaf J Ab.{max u v})]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local irreducible] sheafCohomologyRightDerivedSectionsAddEquiv

theorem sheafTerminalNatIso_coordinate
    (F : Sheaf J Ab.{max u v}) (n : ℕ) (x : F.H n) :
    (sheafCohomologyRightDerivedSectionsNatIso J hT n).hom.app F x =
      sheafCohomologyRightDerivedSectionsAddEquiv J hT F n x := rfl

theorem sheafTerminalNatIso_map_coordinate
    {F G : Sheaf J Ab.{max u v}} (f : F ⟶ G) (n : ℕ) (x : F.H n) :
    sheafCohomologyRightDerivedSectionsAddEquiv J hT G n (Sheaf.H.map f n x) =
      (((sheafSections J Ab.{max u v}).obj (op T)).rightDerived n).map f
        (sheafCohomologyRightDerivedSectionsAddEquiv J hT F n x) := by
  let θ := sheafCohomologyRightDerivedSectionsNatIso J hT n
  have h := ConcreteCategory.congr_hom (θ.hom.naturality f) x
  calc
    _ = θ.hom.app G ((Sheaf.functorH.{max u v,max u v} J n).map f x) :=
      (sheafTerminalNatIso_coordinate J hT G n (Sheaf.H.map f n x)).symm
    _ = (((sheafSections J Ab.{max u v}).obj (op T)).rightDerived n).map f
        (θ.hom.app F x) := h
    _ = _ := congrArg
      ((((sheafSections J Ab.{max u v}).obj (op T)).rightDerived n).map f)
      (sheafTerminalNatIso_coordinate J hT F n x)

end Ladic
