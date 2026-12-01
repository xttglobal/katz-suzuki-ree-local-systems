/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoherentProetaleAbSchemeIsoExtMap

/-! Abelian-sheaf terminal coordinates for the source map. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def proetaleAbSchemeIsoExtTerminalIso (e : X ≅ Y)
    (M : Sheaf (ProEt.topology X) Ab.{u+1}) (n : ℕ) :
    (((sheafSections (ProEt.topology Y) Ab.{u+1}).obj (op (ProEt.mk (𝟙 Y)))).rightDerived n).obj
      ((proetaleAbPushforward e.hom).obj M) ≅
    (((sheafSections (ProEt.topology X) Ab.{u+1}).obj (op (ProEt.mk (𝟙 X)))).rightDerived n).obj M :=
  (exactPrecompRightDerivedIso (proetaleAbPushforward e.hom)
    ((sheafSections (ProEt.topology Y) Ab.{u+1}).obj (op (ProEt.mk (𝟙 Y)))) n).app M ≪≫
    (rightDerivedNatIso _ (proetaleAbPushforwardGlobalSectionsIso e.hom) n).app M

theorem proetaleAbSchemeIsoExtMap_terminalIso_coordinate
    (e : X ≅ Y) (M : Sheaf (ProEt.topology X) Ab.{u+1}) (n : ℕ) (x : M.H n) :
    sheafCohomologyRightDerivedSectionsAddEquiv (ProEt.topology Y)
      (proetaleIdentityIsTerminal Y) ((proetaleAbPushforward e.hom).obj M) n
      (proetaleAbSchemeIsoExtMap e M n x) =
    (proetaleAbSchemeIsoExtTerminalIso e M n).inv
      (sheafCohomologyRightDerivedSectionsAddEquiv
        (ProEt.topology X) (proetaleIdentityIsTerminal X) M n x) :=
  proetaleAbSchemeIsoExtMap_terminal_coordinate e M n x

end Ladic
