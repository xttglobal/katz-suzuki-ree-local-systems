/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoherentCoefficientTargetTerminalApply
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
attribute [local irreducible] sheafCohomologyRightDerivedSectionsAddEquiv largeCoefficientGlobalCohomology
  torsionFreeGlobalCohomologyForgetDerivedIso sheafCohomologyRightDerivedSectionsNatIso
  coefficientGlobalCohomologyExtAddEquiv coefficientPushforwardGlobalCohomologyIso
  largeCoefficientPushforwardUnderlyingIso

theorem coefficientSchemeIsoExtTargetCoordinate_terminal
    (e : X ≅ Y) (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) (n : ℕ)
    (x : (largeCoefficientGlobalCohomology L Y n).obj
      ((largeCoefficientPushforward L e.hom).obj M)) :
    sheafCohomologyRightDerivedSectionsAddEquiv
      (ProEt.topology Y) (proetaleIdentityIsTerminal Y)
      ((proetaleAbPushforward e.hom).obj
        ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M)) n
      (coefficientSchemeIsoExtTargetCoordinate L e M n x) =
    (((sheafSections (ProEt.topology Y) Ab.{u+1}).obj
      (op (ProEt.mk (𝟙 Y)))).rightDerived n).map
      ((largeCoefficientPushforwardUnderlyingIso L e.hom).hom.app M)
      ((torsionFreeGlobalCohomologyForgetDerivedIso L Y n).hom.app
        ((largeCoefficientPushforward L e.hom).obj M) x) := by
  let PM : SheafOfModules.{u+1} (largeCoefficientRing Y L) :=
    (largeCoefficientPushforward L e.hom).obj M
  let ΓY : Sheaf (ProEt.topology Y) Ab.{u+1} ⥤ Ab.{u+1} :=
    (sheafSections (ProEt.topology Y) Ab.{u+1}).obj (op (ProEt.mk (𝟙 Y)))
  let δ := (largeCoefficientPushforwardUnderlyingIso L e.hom).hom.app M
  have he := coefficientGlobalCohomologyExtAddEquiv_terminal_coordinate L Y PM n x
  have hv := coefficientSchemeIsoExtTargetCoordinate_terminal_apply L e M n x
  exact hv.trans (congrArg ((ΓY.rightDerived n).map δ) he)

end Ladic
