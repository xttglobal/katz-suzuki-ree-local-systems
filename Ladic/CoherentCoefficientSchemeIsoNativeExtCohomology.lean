/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoherentCoefficientSchemeIsoExtTerminalCoordinates

/-! The same coefficient-module scheme-Iso transport is carried by the
same original LES comparison to the Ext/source direct-image map. The
original underlying-sheaf isomorphism is retained explicitly. -/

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
  torsionFreeGlobalCohomologyForgetDerivedIso
  sheafCohomologyRightDerivedSectionsNatIso
  coefficientGlobalCohomologyExtAddEquiv proetaleAbSchemeIsoExtMap
  coefficientPushforwardGlobalCohomologyIso largeCoefficientPushforwardUnderlyingIso

theorem coefficientSchemeIsoNativeExtCohomology_transport
    (e : X ≅ Y) (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) (n : ℕ) :
    (coefficientSchemeIsoExtTargetCoordinate L e M n : _ → _) =
      fun x => proetaleAbSchemeIsoExtMap e
        ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M) n
        (coefficientSchemeIsoExtSourceCoordinate L e M n x) := by
  funext x
  let UM := (SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M
  let E := proetaleAbSchemeIsoExtTerminalIso e UM n
  let σY := sheafCohomologyRightDerivedSectionsAddEquiv
    (ProEt.topology Y) (proetaleIdentityIsTerminal Y) ((proetaleAbPushforward e.hom).obj UM) n
  let σX := sheafCohomologyRightDerivedSectionsAddEquiv
    (ProEt.topology X) (proetaleIdentityIsTerminal X) UM n
  let μ := coefficientSchemeIsoExtSourceCoordinate L e M n
  let ν := coefficientSchemeIsoExtTargetCoordinate L e M n
  have hc : σX (μ x) = E.hom (σY (ν x)) :=
    coefficientSchemeIsoExtCoordinates_terminal_square L e M n x
  have hk : σY (proetaleAbSchemeIsoExtMap e UM n (μ x)) = E.inv (σX (μ x)) :=
    proetaleAbSchemeIsoExtMap_terminalIso_coordinate e UM n (μ x)
  apply σY.injective
  calc
    σY (ν x) = E.inv (E.hom (σY (ν x))) :=
      (E.addCommGroupIsoToAddEquiv.symm_apply_apply _).symm
    _ = E.inv (σX (μ x)) := congrArg E.inv hc.symm
    _ = _ := hk.symm

end Ladic
