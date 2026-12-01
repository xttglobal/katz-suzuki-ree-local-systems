/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoefficientGlobalCohomologyExactSequence
import Ladic.ModuleForgetNatIsoAddEquivCoordinates

/-! The comparison used to define the coefficient LES has the same
terminal-derived coordinate as the original forget Iso. Both comparison
maps retain their definitions. -/

noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable (L : Type u) [CommRing L] [Module.IsTorsionFree ℤ L]
  [TopologicalSpace L] [IsTopologicalRing L] (X : Scheme.{u})
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local irreducible] torsionFreeGlobalCohomologyForgetDerivedIso
  largeCoefficientGlobalCohomology sheafCohomologyRightDerivedSectionsNatIso

theorem coefficientGlobalCohomologyExtAddEquiv_terminal_coordinate
    (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) (n : ℕ)
    (x : (largeCoefficientGlobalCohomology L X n).obj M) :
    sheafCohomologyRightDerivedSectionsAddEquiv
      (ProEt.topology X) (proetaleIdentityIsTerminal X)
      ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M) n
      (coefficientGlobalCohomologyExtAddEquiv L X M n x) =
    (torsionFreeGlobalCohomologyForgetDerivedIso L X n).hom.app M x := by
  rw [← sheafCohomologyRightDerivedSectionsNatIso_hom_apply]
  exact moduleForgetNatIsoAddEquiv_inverse_comparison
    (largeCoefficientGlobalCohomology L X n)
    (SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L) ⋙
      ((sheafSections (ProEt.topology X) Ab.{u+1}).obj
        (op (ProEt.mk (𝟙 X)))).rightDerived n)
    (SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L) ⋙
      Sheaf.functorH.{u+1,u+1} (ProEt.topology X) n)
    (torsionFreeGlobalCohomologyForgetDerivedIso L X n)
    (Functor.isoWhiskerLeft (SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L))
      (sheafCohomologyRightDerivedSectionsNatIso
        (ProEt.topology X) (proetaleIdentityIsTerminal X) n)) M x

end Ladic
