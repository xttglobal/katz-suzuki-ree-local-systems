/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoherentCoefficientSchemeIsoForgetDerivedSquare
import Ladic.CoefficientGlobalCohomologyForgetSections
import Ladic.CoherentProetaleAbSchemeIsoExtMap

/-! Two additive coordinates for the coefficient scheme-Iso transport
and its underlying-sheaf Iso. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable (L : Type u) [CommRing L] [Module.IsTorsionFree ℤ L]
  [TopologicalSpace L] [IsTopologicalRing L] {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local irreducible] largeCoefficientGlobalCohomology
  torsionFreeGlobalCohomologyForgetDerivedIso coefficientGlobalCohomologyExtAddEquiv
  coefficientPushforwardGlobalCohomologyIso largeCoefficientPushforwardUnderlyingIso

def coefficientSchemeIsoExtSourceCoordinate
    (e : X ≅ Y) (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) (n : ℕ) :
    (largeCoefficientGlobalCohomology L Y n).obj
        ((largeCoefficientPushforward L e.hom).obj M) ≃+
      ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M).H n :=
  ((coefficientPushforwardGlobalCohomologyIso L e.hom n).app M).toLinearEquiv.toAddEquiv.trans
    (coefficientGlobalCohomologyExtAddEquiv L X M n)

def coefficientSchemeIsoExtTargetCoordinate
    (e : X ≅ Y) (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) (n : ℕ) :
    (largeCoefficientGlobalCohomology L Y n).obj
        ((largeCoefficientPushforward L e.hom).obj M) ≃+
      ((proetaleAbPushforward e.hom).obj
        ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M)).H n :=
  (coefficientGlobalCohomologyExtAddEquiv L Y
    ((largeCoefficientPushforward L e.hom).obj M) n).trans
      (((Sheaf.functorH.{u+1,u+1} (ProEt.topology Y) n).mapIso
        ((largeCoefficientPushforwardUnderlyingIso L e.hom).app M)).addCommGroupIsoToAddEquiv)

end Ladic
