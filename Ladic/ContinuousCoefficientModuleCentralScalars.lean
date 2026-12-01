/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeRightDerivedCentralScalars
import Ladic.CoefficientGlobalSections
import Ladic.CoefficientCharacter

/-! Original constant coefficient multiplication defines module sheaf
endomorphisms, and its action on module-valued derived global sections
agrees with the target ModuleCat scalar action. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  (X : Scheme.{u}) (a : L)

def continuousCoefficientModuleScalarEnd
    (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) : End M :=
  coefficientScalar M (ULift.up a)

def continuousCoefficientModuleScalarNatural :
    𝟭 (SheafOfModules.{u+1} (largeCoefficientRing X L)) ⟶
      𝟭 (SheafOfModules.{u+1} (largeCoefficientRing X L)) where
  app M := continuousCoefficientModuleScalarEnd L X a M
  naturality {M N} φ := by
    ext U m
    exact ((φ.val.app U).hom.map_smul (largeCoefficientConstantMap L U.unop a) m).symm

theorem continuousCoefficientGlobalSectionsScalar
    (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) :
    (largeCoefficientGlobalSections L X).map
      (continuousCoefficientModuleScalarNatural L X a |>.app M) =
        a • 𝟙 ((largeCoefficientGlobalSections L X).obj M) := by
  ext m
  rfl

theorem continuousCoefficientGlobalCohomologyScalar
    (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) (n : ℕ) :
    (largeCoefficientGlobalCohomology L X n).map
      (continuousCoefficientModuleScalarEnd L X a M) =
        a • 𝟙 ((largeCoefficientGlobalCohomology L X n).obj M) :=
  nativeRightDerivedCentralScalar (largeCoefficientGlobalSections L X)
    (continuousCoefficientModuleScalarNatural L X a) a
    (continuousCoefficientGlobalSectionsScalar L X a) M n

end Ladic
