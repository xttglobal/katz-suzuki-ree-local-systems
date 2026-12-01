/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.TorsionFreeCoefficientGlobalCohomology
import Ladic.SheafCohomologyRightDerivedSectionsNaturality

/-! The integral coefficient-module comparison is natural for module
sheaf morphisms; its components are the already proved object
comparisons, not a replacement comparison. -/
noncomputable section
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : Type u) [CommRing L] [Module.IsTorsionFree ℤ L]
  [TopologicalSpace L] [IsTopologicalRing L] (X : Scheme.{u})

def torsionFreeGlobalCohomologyForgetNatIso (n : ℕ) :
    largeCoefficientGlobalCohomology L X n ⋙ forget₂ (ModuleCat.{u+1} L) Ab.{u+1} ≅
      SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L) ⋙
        Sheaf.functorH.{u+1,u+1} (ProEt.topology X) n :=
  torsionFreeGlobalCohomologyForgetDerivedIso L X n ≪≫
    Functor.isoWhiskerLeft (SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L))
      (sheafCohomologyRightDerivedSectionsNatIso.{u+1,u}
        (ProEt.topology X) (proetaleIdentityIsTerminal X) n).symm

theorem torsionFreeGlobalCohomologyForgetNatIso_app
    (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) (n : ℕ) :
    (torsionFreeGlobalCohomologyForgetNatIso L X n).app M =
      torsionFreeGlobalCohomologyForgetObjIso L X M n := rfl

end Ladic
