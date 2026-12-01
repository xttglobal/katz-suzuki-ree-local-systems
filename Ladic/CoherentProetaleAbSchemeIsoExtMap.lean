/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoherentProetaleAbSchemeIsoExtCohomology

/-! A typed interface to the integer-source Ext map. The map is unchanged;
its domain and codomain expose only abelian sheaves. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def proetaleAbSchemeIsoExtMap (e : X ≅ Y)
    (M : Sheaf (ProEt.topology X) Ab.{u+1}) (n : ℕ) :
    M.H n →+ ((proetaleAbPushforward e.hom).obj M).H n :=
  exactFunctorSourceExtTransport (proetaleAbPushforward e.hom)
    (proetaleAbIntegerDirectImageSource e.hom) M n

theorem proetaleAbSchemeIsoExtMap_terminal_coordinate
    (e : X ≅ Y) (M : Sheaf (ProEt.topology X) Ab.{u+1}) (n : ℕ) (x : M.H n) :
    sheafCohomologyRightDerivedSectionsAddEquiv
      (ProEt.topology Y) (proetaleIdentityIsTerminal Y)
      ((proetaleAbPushforward e.hom).obj M) n
      (proetaleAbSchemeIsoExtMap e M n x) =
    (((proetaleAbPushforwardGlobalSectionsIso e.hom).inv.rightDerived n).app M ≫
      (exactPrecompRightDerivedIso (proetaleAbPushforward e.hom)
        ((sheafSections (ProEt.topology Y) Ab.{u+1}).obj
          (op (ProEt.mk (𝟙 Y)))) n).inv.app M)
      (sheafCohomologyRightDerivedSectionsAddEquiv
        (ProEt.topology X) (proetaleIdentityIsTerminal X) M n x) :=
  proetaleAbSchemeIsoExtCohomology_transport e M n x

end Ladic
