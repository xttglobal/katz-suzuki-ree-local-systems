/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AlgebraTensorPresheafMonoidal
public import Ladic.GeometricProetaleModuleComparison
public import Ladic.ModuleTensor

/-! Geometric realization of finite projective affine modules respects the
tensor and structural unit. The comparisons come from the canonical
scalar-extension presheaf isomorphisms and sheafification counit. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : Type u) [CommRing R]
  (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module.Finite R M] [Module.Projective R M]
  [Module.Finite R N] [Module.Projective R N]

def affineProetaleModuleTensorIso :
    affineProetaleModule R (M ⊗[R] N) ≅
      moduleTensor (R := (largeProetaleStructureRing (Spec (.of R))).obj)
        (affineProetaleModule R M) (affineProetaleModule R N) :=
  (asIso ((PresheafOfModules.sheafificationAdjunction
    (R := frameCoefficientRing (largeProetaleStructureRing (Spec (.of R))))
    (𝟙 _)).counit.app (affineProetaleModule R (M ⊗[R] N)))).symm ≪≫
      (PresheafOfModules.sheafification
        (R := frameCoefficientRing (largeProetaleStructureRing (Spec (.of R))))
        (𝟙 _)).mapIso
          (algebraTensorPresheafTensorIso (affineProetaleAlgebraPresheaf R) M N)

/-- Geometric pullback sections of M tensor N identify with the sheaf
tensor of geometric pullback sections of M and N. -/
def geometricProetaleModuleTensorIso :
    geometricProetaleModule R (M ⊗[R] N) ≅
      moduleTensor (R := (largeProetaleStructureRing (Spec (.of R))).obj)
        (geometricProetaleModule R M) (geometricProetaleModule R N) :=
  (affineProetaleModuleGeometricIso R (M ⊗[R] N)).symm ≪≫
    affineProetaleModuleTensorIso R M N ≪≫
      moduleTensorIso (R := (largeProetaleStructureRing (Spec (.of R))).obj)
        (affineProetaleModuleGeometricIso R M) (affineProetaleModuleGeometricIso R N)

def affineProetaleModuleUnitIso :
    affineProetaleModule R R ≅
      SheafOfModules.unit (frameCoefficientRing (largeProetaleStructureRing (Spec (.of R)))) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (algebraTensorPresheafUnitIso (affineProetaleAlgebraPresheaf R))

/-- The affine algebraic unit realizes as the structural module unit. -/
def geometricProetaleModuleUnitIso :
    geometricProetaleModule R R ≅
      SheafOfModules.unit (frameCoefficientRing (largeProetaleStructureRing (Spec (.of R)))) :=
  (affineProetaleModuleGeometricIso R R).symm ≪≫ affineProetaleModuleUnitIso R

end Ladic
