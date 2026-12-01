/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SheafCohomologyRightDerivedSections
import Ladic.ExtRightDerivedTransportNaturality

/-! Naturality of the proved comparison between Ext-defined sheaf
cohomology and derived terminal evaluation. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{max u v}] {T : C} (hT : IsTerminal T)
  [HasInjectiveResolutions (Sheaf J Ab.{max u v})]
  [HasExt.{max u v} (Sheaf J Ab.{max u v})]

theorem sheafCohomologyRightDerivedSectionsAddEquiv_naturality
    {F G : Sheaf J Ab.{max u v}} (g : F ⟶ G) (n : ℕ) (x : F.H n) :
    sheafCohomologyRightDerivedSectionsAddEquiv J hT G n (Sheaf.H.map g n x) =
      (((sheafSections J Ab.{max u v}).obj (op T)).rightDerived n).map g
        (sheafCohomologyRightDerivedSectionsAddEquiv J hT F n x) := by
  exact extRightDerivedTransportAddEquiv_naturality
    ((constantSheaf J Ab.{max u v}).obj (AddCommGrpCat.of (ULift ℤ)))
    ((sheafSections J Ab.{max u v}).obj (op T))
    (constantIntCoyonedaSectionsIso J hT) g n x

def sheafCohomologyRightDerivedSectionsNatIso (n : ℕ) :
    Sheaf.functorH.{max u v,max u v} J n ≅
      ((sheafSections J Ab.{max u v}).obj (op T)).rightDerived n :=
  NatIso.ofComponents (fun F => sheafCohomologyRightDerivedSectionsObjIso J hT F n) (by
    intro F G g
    ext x
    exact sheafCohomologyRightDerivedSectionsAddEquiv_naturality J hT g n x)

end Ladic
