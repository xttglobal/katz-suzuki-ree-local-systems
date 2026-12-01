/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricProetaleModuleLinearIso
public import Ladic.TensorOpenSectionsComparison
public import Ladic.ModuleSheafULiftIsoDown

/-! Isomorphism of geometric realizations reflects algebraic module
isomorphism. The proof uses the original tilde sheaves and their fully
faithful global-sections adjunction, not a stipulated reconstruction map. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : Type u) [CommRing R]
  (M : Type u) [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- Restricting the tensor realization gives the lifted original tilde
sheaf, with all open restriction maps preserved. -/
def affineTensorZariskiIso :
    (proetaleZariskiNativeModuleRestriction (Spec (.of R))).obj
      (affineProetaleModule R M) ≅
        moduleSheafULift.{u,u,u+1} (tilde (R := CommRingCat.of R) (ModuleCat.of R M)) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U => affineTensorZariskiSectionsIso R M U.unop)
      (by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact affineTensorZariskiSectionsIso_naturality R M f.unop x))

/-- The restriction of geometric realization is the lifted tilde sheaf
of the same algebraic module. -/
def geometricProetaleModuleTildeLiftIso :
    (proetaleZariskiNativeModuleRestriction (Spec (.of R))).obj
      (geometricProetaleModule R M) ≅
        moduleSheafULift.{u,u,u+1} (tilde (R := CommRingCat.of R) (ModuleCat.of R M)) :=
  (proetaleZariskiNativeModuleRestriction (Spec (.of R))).mapIso
    (affineProetaleModuleGeometricIso R M).symm ≪≫ affineTensorZariskiIso R M

variable {M} {N : Type u} [AddCommGroup N] [Module R N]
  [Module.Finite R N] [Module.Projective R N]

/-- Recover an algebraic linear equivalence from a geometric
module-sheaf isomorphism on Spec R. -/
def geometricProetaleModuleIsoToLinearEquiv
    (e : geometricProetaleModule R M ≅ geometricProetaleModule R N) : M ≃ₗ[R] N :=
  ((tilde.fullyFaithfulFunctor (R := CommRingCat.of R)).preimageIso
    (moduleSheafULiftIsoDown.{u,u,u+1}
      ((geometricProetaleModuleTildeLiftIso R M).symm ≪≫
        (proetaleZariskiNativeModuleRestriction (Spec (.of R))).mapIso e ≪≫
          geometricProetaleModuleTildeLiftIso R N))).toLinearEquiv

theorem geometricProetaleModule_isomorphic_iff :
    Nonempty (geometricProetaleModule R M ≅ geometricProetaleModule R N) ↔
      Nonempty (M ≃ₗ[R] N) :=
  ⟨fun ⟨e⟩ => ⟨geometricProetaleModuleIsoToLinearEquiv R e⟩,
    fun ⟨e⟩ => ⟨geometricProetaleModuleLinearIso R e⟩⟩

end Ladic
