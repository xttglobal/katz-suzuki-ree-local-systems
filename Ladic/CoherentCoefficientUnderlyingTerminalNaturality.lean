/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoherentProetaleAbSchemeIsoExtTerminalCoordinates
import Ladic.CoefficientPushforwardUnderlyingSheaf
import Ladic.SheafTerminalNatIsoCoordinates

/-! Terminal-derived naturality for the same underlying-sheaf morphism,
independent of the module-valued RΓ and its coordinate map. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable (L : Type u) [CommRing L] [Module.IsTorsionFree ℤ L]
  [TopologicalSpace L] [IsTopologicalRing L] {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local irreducible] largeCoefficientPushforwardUnderlyingIso
  sheafCohomologyRightDerivedSectionsNatIso
  sheafCohomologyRightDerivedSectionsAddEquiv

theorem coefficientUnderlyingIso_terminal_naturality
    (e : X ≅ Y) (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) (n : ℕ)
    (y : ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing Y L)).obj
      ((largeCoefficientPushforward L e.hom).obj M)).H n) :
    sheafCohomologyRightDerivedSectionsAddEquiv
      (ProEt.topology Y) (proetaleIdentityIsTerminal Y)
      ((proetaleAbPushforward e.hom).obj
        ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M)) n
      (Sheaf.H.map ((largeCoefficientPushforwardUnderlyingIso L e.hom).hom.app M) n y) =
    (((sheafSections (ProEt.topology Y) Ab.{u+1}).obj
      (op (ProEt.mk (𝟙 Y)))).rightDerived n).map
      ((largeCoefficientPushforwardUnderlyingIso L e.hom).hom.app M)
      (sheafCohomologyRightDerivedSectionsAddEquiv
        (ProEt.topology Y) (proetaleIdentityIsTerminal Y)
        ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing Y L)).obj
          ((largeCoefficientPushforward L e.hom).obj M)) n y) := by
  let A : Sheaf (ProEt.topology Y) Ab.{u+1} :=
    (SheafOfModules.toSheaf.{u+1} (largeCoefficientRing Y L)).obj
      ((largeCoefficientPushforward L e.hom).obj M)
  let B : Sheaf (ProEt.topology Y) Ab.{u+1} :=
    (proetaleAbPushforward e.hom).obj
      ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M)
  let δ : A ⟶ B := (largeCoefficientPushforwardUnderlyingIso L e.hom).hom.app M
  exact sheafTerminalNatIso_map_coordinate
    (F := A) (G := B) (ProEt.topology Y) (proetaleIdentityIsTerminal Y) δ n y

end Ladic
