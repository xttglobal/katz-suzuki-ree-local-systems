/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoherentCoefficientSchemeIsoExtCoordinates

/-! Application of the same target coordinate is the Sheaf.H map of the same
underlying-sheaf Iso, after the original LES comparison. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable (L : Type u) [CommRing L] [Module.IsTorsionFree ℤ L]
  [TopologicalSpace L] [IsTopologicalRing L] {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local irreducible] largeCoefficientGlobalCohomology
  coefficientGlobalCohomologyExtAddEquiv largeCoefficientPushforwardUnderlyingIso

theorem coefficientSchemeIsoExtTargetCoordinate_apply
    (e : X ≅ Y) (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) (n : ℕ)
    (x : (largeCoefficientGlobalCohomology L Y n).obj
      ((largeCoefficientPushforward L e.hom).obj M)) :
    coefficientSchemeIsoExtTargetCoordinate L e M n x =
    Sheaf.H.map ((largeCoefficientPushforwardUnderlyingIso L e.hom).hom.app M) n
      (coefficientGlobalCohomologyExtAddEquiv L Y
        ((largeCoefficientPushforward L e.hom).obj M) n x) := by
  let EY := coefficientGlobalCohomologyExtAddEquiv L Y
    ((largeCoefficientPushforward L e.hom).obj M) n
  let q := (Sheaf.functorH.{u+1,u+1} (ProEt.topology Y) n).mapIso
    ((largeCoefficientPushforwardUnderlyingIso L e.hom).app M)
  calc
    _ = q.hom (EY x) := by
      change (EY.trans q.addCommGroupIsoToAddEquiv) x = q.hom (EY x)
      exact Iso.addCommGroupIsoToAddEquiv_apply q (EY x)
    _ = _ := rfl

end Ladic
