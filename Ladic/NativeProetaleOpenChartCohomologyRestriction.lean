/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.InverseImageTerminalRestrictionCohomology
import Ladic.NativeProetaleOpenDerivedRestrictionSquare
import Ladic.NativeProetaleOpenGmInverseImage

/-! Open cohomology, compared with derived evaluation at the original
chart. The higher map square is produced from the inverse-image
adjunction and ordinary chart restriction. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

def nativeLiteralOpenCohomologyChartDerivedAddEquiv
    (F : Sheaf (ProEt.topology X) Ab.{u+1}) (n : ℕ) := by
  letI := nativeLiteralOpenRestriction_additive j
  letI := nativeLiteralOpenRestriction_preservesHomology j
  letI := nativeLiteralOpenRestriction_preservesInjectiveObjects j
  exact inverseImageTerminalRestrictionCohomologyAddEquiv
    (proetaleBaseChange j) (proetaleBaseChangeIdentityIsTerminal j)
    ((sheafSections (ProEt.topology X) Ab.{u+1}).obj (op (ProEt.mk j)))
    (nativeOpenRestrictionBaseChangeChartSectionsIso j) F n

def nativeOpenCohomologyPullback_chartRestriction_square
    (F : Sheaf (ProEt.topology X) Ab.{u+1}) (n : ℕ) (x : F.H n) := by
  letI := nativeLiteralOpenRestriction_additive j
  letI := nativeLiteralOpenRestriction_preservesHomology j
  letI := nativeLiteralOpenRestriction_preservesInjectiveObjects j
  exact inverseImageTerminalRestrictionCohomology_square
    (proetaleBaseChange j) (proetaleIdentityIsTerminal X)
    (proetaleBaseChangeIdentityIsTerminal j) (proetaleAbInverseImageAdjunction j)
    ((sheafSections (ProEt.topology X) Ab.{u+1}).obj (op (ProEt.mk j)))
    (nativeProetaleRestrictionInverseImageIso j)
    (nativeOpenRestrictionBaseChangeChartSectionsIso j)
    ((sheafSections (ProEt.topology X) Ab.{u+1}).map
      (nativeProetaleObjectTerminalHom (ProEt.mk j)).op)
    (nativeOpenTerminalSections_restriction_square j) F n x

end Ladic
