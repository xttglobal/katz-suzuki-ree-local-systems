/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoherentCoefficientSchemeIsoExtSourceTerminalCoordinate
import Ladic.CoherentCoefficientSchemeIsoExtTargetTerminalCoordinate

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
attribute [local irreducible] sheafCohomologyRightDerivedSectionsAddEquiv
  largeCoefficientGlobalCohomology
  torsionFreeGlobalCohomologyForgetDerivedIso sheafCohomologyRightDerivedSectionsNatIso
  coefficientGlobalCohomologyExtAddEquiv coefficientPushforwardGlobalCohomologyIso
  largeCoefficientPushforwardUnderlyingIso

theorem coefficientSchemeIsoExtCoordinates_terminal_square
    (e : X ≅ Y) (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) (n : ℕ)
    (x : (largeCoefficientGlobalCohomology L Y n).obj
      ((largeCoefficientPushforward L e.hom).obj M)) :
    sheafCohomologyRightDerivedSectionsAddEquiv
      (ProEt.topology X) (proetaleIdentityIsTerminal X)
      ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M) n
      (coefficientSchemeIsoExtSourceCoordinate L e M n x) =
    (proetaleAbSchemeIsoExtTerminalIso e
      ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M) n).hom
      (sheafCohomologyRightDerivedSectionsAddEquiv
        (ProEt.topology Y) (proetaleIdentityIsTerminal Y)
        ((proetaleAbPushforward e.hom).obj
          ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M)) n
        (coefficientSchemeIsoExtTargetCoordinate L e M n x)) := by
  let UM := (SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M
  let PM := (largeCoefficientPushforward L e.hom).obj M
  let ρ := (coefficientPushforwardGlobalCohomologyIso L e.hom n).hom.app M
  let ηX := (torsionFreeGlobalCohomologyForgetDerivedIso L X n).hom.app M
  let ηY := (torsionFreeGlobalCohomologyForgetDerivedIso L Y n).hom.app PM
  let δ := (largeCoefficientPushforwardUnderlyingIso L e.hom).hom.app M
  let ΓY := (sheafSections (ProEt.topology Y) Ab.{u+1}).obj (op (ProEt.mk (𝟙 Y)))
  let E := proetaleAbSchemeIsoExtTerminalIso e UM n
  let σY := sheafCohomologyRightDerivedSectionsAddEquiv
    (ProEt.topology Y) (proetaleIdentityIsTerminal Y) ((proetaleAbPushforward e.hom).obj UM) n
  have h := ConcreteCategory.congr_hom (coefficientSchemeIsoForgetDerived_square L e M n) x
  dsimp only [Functor.comp_obj] at h
  change ηX (ρ x) = E.hom ((ΓY.rightDerived n).map δ (ηY x)) at h
  calc
    _ = ηX (ρ x) := coefficientSchemeIsoExtSourceCoordinate_terminal L e M n x
    _ = E.hom ((ΓY.rightDerived n).map δ (ηY x)) := h
    _ = E.hom (σY (coefficientSchemeIsoExtTargetCoordinate L e M n x)) :=
      congrArg E.hom (coefficientSchemeIsoExtTargetCoordinate_terminal L e M n x).symm

end Ladic
