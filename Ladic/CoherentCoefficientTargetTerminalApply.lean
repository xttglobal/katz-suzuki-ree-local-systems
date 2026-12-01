/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoherentCoefficientUnderlyingTerminalNaturality
import Ladic.CoherentCoefficientSchemeIsoExtTargetApply

/-! Evaluate the same target ν coordinate before identifying its source
with module-valued RΓ. This uses only sheaf naturality. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable (L : Type u) [CommRing L] [Module.IsTorsionFree ℤ L]
  [TopologicalSpace L] [IsTopologicalRing L] {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local irreducible] sheafCohomologyRightDerivedSectionsAddEquiv largeCoefficientGlobalCohomology
  coefficientGlobalCohomologyExtAddEquiv largeCoefficientPushforwardUnderlyingIso
  sheafCohomologyRightDerivedSectionsNatIso

theorem coefficientSchemeIsoExtTargetCoordinate_terminal_apply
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
      (sheafCohomologyRightDerivedSectionsAddEquiv
        (ProEt.topology Y) (proetaleIdentityIsTerminal Y)
        ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing Y L)).obj
          ((largeCoefficientPushforward L e.hom).obj M)) n
        (coefficientGlobalCohomologyExtAddEquiv L Y
          ((largeCoefficientPushforward L e.hom).obj M) n x)) := by
  let B : Sheaf (ProEt.topology Y) Ab.{u+1} :=
    (proetaleAbPushforward e.hom).obj
      ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M)
  let σB := sheafCohomologyRightDerivedSectionsAddEquiv
    (ProEt.topology Y) (proetaleIdentityIsTerminal Y) B n
  have hv := coefficientSchemeIsoExtTargetCoordinate_apply L e M n x
  calc
    _ = σB (Sheaf.H.map ((largeCoefficientPushforwardUnderlyingIso L e.hom).hom.app M) n
        (coefficientGlobalCohomologyExtAddEquiv L Y
          ((largeCoefficientPushforward L e.hom).obj M) n x)) := congrArg σB hv
    _ = _ := coefficientUnderlyingIso_terminal_naturality L e M n
      (coefficientGlobalCohomologyExtAddEquiv L Y
        ((largeCoefficientPushforward L e.hom).obj M) n x)

end Ladic
