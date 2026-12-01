/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoherentCoefficientSchemeIsoExtCoordinates
import Ladic.CoherentProetaleAbSchemeIsoExtTerminalCoordinates

/-! The same accepted source and target coordinate equivalences have
independent terminal-derived coordinates. The original derived forget
square is then expressed in exactly those two coordinates. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable (L : Type u) [CommRing L] [Module.IsTorsionFree ℤ L]
  [TopologicalSpace L] [IsTopologicalRing L] {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local irreducible] largeCoefficientGlobalCohomology
  torsionFreeGlobalCohomologyForgetDerivedIso sheafCohomologyRightDerivedSectionsNatIso
  coefficientGlobalCohomologyExtAddEquiv coefficientPushforwardGlobalCohomologyIso
  largeCoefficientPushforwardUnderlyingIso

theorem coefficientSchemeIsoExtSourceCoordinate_terminal
    (e : X ≅ Y) (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) (n : ℕ)
    (x : (largeCoefficientGlobalCohomology L Y n).obj
      ((largeCoefficientPushforward L e.hom).obj M)) :
    sheafCohomologyRightDerivedSectionsAddEquiv
      (ProEt.topology X) (proetaleIdentityIsTerminal X)
      ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M) n
      (coefficientSchemeIsoExtSourceCoordinate L e M n x) =
    (torsionFreeGlobalCohomologyForgetDerivedIso L X n).hom.app M
      ((coefficientPushforwardGlobalCohomologyIso L e.hom n).hom.app M x) :=
  coefficientGlobalCohomologyExtAddEquiv_terminal_coordinate L X M n _

end Ladic
