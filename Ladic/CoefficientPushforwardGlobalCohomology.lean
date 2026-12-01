/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientGlobalSections
public import Ladic.InjectiveResolutionMap
public import Ladic.RightDerivedExactPostcomp

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local irreducible] exactPrecompRightDerivedIso rightDerivedNatIso
  largeCoefficientPushforwardGlobalSectionsIso

/-- Exact geometric direct image which preserves injectives commutes
with independently derived coefficient-module global sections. The
ordinary comparison is the base-change/terminal-object map. -/
def coefficientPushforwardGlobalCohomologyIso
    (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [(largeCoefficientPushforward L f).PreservesHomology]
    [(largeCoefficientPushforward L f).PreservesInjectiveObjects] (n : ℕ) :
    largeCoefficientPushforward L f ⋙ largeCoefficientGlobalCohomology L Y n ≅
      largeCoefficientGlobalCohomology L X n :=
  exactPrecompRightDerivedIso (largeCoefficientPushforward L f)
      (largeCoefficientGlobalSections L Y) n ≪≫
    rightDerivedNatIso _ (largeCoefficientPushforwardGlobalSectionsIso L f) n

end Ladic
