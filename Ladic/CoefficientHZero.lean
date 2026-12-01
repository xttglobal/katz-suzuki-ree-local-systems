/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientGlobalSections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The module global-section functor is left exact: it is terminal site
evaluation followed by restriction to constant coefficient scalars. -/
instance largeCoefficientGlobalSections_preservesFiniteLimits
    (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
    (X : Scheme.{u}) : PreservesFiniteLimits (largeCoefficientGlobalSections L X) := by
  letI : CommRing ((largeCoefficientRing X L).obj.obj
      (Opposite.op (Scheme.ProEt.mk (𝟙 X)))) :=
    inferInstanceAs (CommRing C(X, ULift.{u + 1} L))
  unfold largeCoefficientGlobalSections largeCoefficientSections
  infer_instance

/-- Degree zero of the module cohomology is global sections, by the
standard degree-zero derived-functor theorem. -/
def largeCoefficientGlobalCohomologyZeroIso
    (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
    (X : Scheme.{u}) :
    largeCoefficientGlobalCohomology L X 0 ≅ largeCoefficientGlobalSections L X :=
  (largeCoefficientGlobalSections L X).rightDerivedZeroIsoSelf

/-- A continuous coefficient function on a preirreducible space is constant
when the coefficient space is Hausdorff. -/
theorem continuousMap_preirreducible_apply_eq
    {X : Type u} [TopologicalSpace X] [PreirreducibleSpace X]
    {L : Type v} [TopologicalSpace L] [T2Space L] (f : C(X, L)) (x y : X) :
    f x = f y := by
  have h : IsPreirreducible (Set.range f) := by
    simpa only [Set.image_univ] using
      (PreirreducibleSpace.isPreirreducible_univ (X := X)).image f f.continuous.continuousOn
  exact h.subsingleton (Set.mem_range_self x) (Set.mem_range_self y)

/-- The coefficient line has exactly constant global sections on a nonempty
irreducible scheme. The target is the coefficient module in the universe used
by geometric sheaves. -/
def irreducibleCoefficientUnitGlobalSectionsIso
    (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L] [T2Space L]
    (X : Scheme.{u}) [IrreducibleSpace X] :
    (largeCoefficientGlobalSections L X).obj (SheafOfModules.unit.{u, u + 1, u + 1} (largeCoefficientRing X L)) ≅
      ModuleCat.of L (ULift.{u + 1} L) := by
  let x₀ : X := Classical.choice inferInstance
  let M : ModuleCat.{u + 1} L := (largeCoefficientGlobalSections L X).obj
    (SheafOfModules.unit.{u, u + 1, u + 1} (largeCoefficientRing X L))
  letI : Module L M := M.isModule
  let e : M ≃ₗ[L] ULift.{u + 1} L := {
    toFun := fun f => (show C(X, ULift.{u + 1} L) from f) x₀
    invFun := fun c => (show C(X, ULift.{u + 1} L) from ContinuousMap.const X c)
    left_inv := fun f => by
      change ContinuousMap.const X ((show C(X, ULift.{u + 1} L) from f) x₀) =
        (show C(X, ULift.{u + 1} L) from f)
      apply ContinuousMap.ext
      intro x
      exact (continuousMap_preirreducible_apply_eq
        (show C(X, ULift.{u + 1} L) from f) x x₀).symm
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact e.toModuleIso

/-- Degree-zero module cohomology of the coefficient unit is the
coefficient line on an irreducible scheme. -/
def irreducibleCoefficientUnitHZeroIso
    (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L] [T2Space L]
    (X : Scheme.{u}) [IrreducibleSpace X] :
    (largeCoefficientGlobalCohomology L X 0).obj (SheafOfModules.unit.{u, u + 1, u + 1} (largeCoefficientRing X L)) ≅
      ModuleCat.of L (ULift.{u + 1} L) :=
  (largeCoefficientGlobalCohomologyZeroIso L X).app _ ≪≫
    irreducibleCoefficientUnitGlobalSectionsIso L X

/-- The rank-one identification without the harmless universe lift. -/
def irreducibleCoefficientUnitHZeroLinearEquiv
    (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L] [T2Space L]
    (X : Scheme.{u}) [IrreducibleSpace X] :
    (largeCoefficientGlobalCohomology L X 0).obj
        (SheafOfModules.unit.{u, u + 1, u + 1} (largeCoefficientRing X L)) ≃ₗ[L] L :=
  (irreducibleCoefficientUnitHZeroIso L X).toLinearEquiv.trans ULift.moduleEquiv

theorem irreducibleCoefficientUnitHZero_finite
    (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L] [T2Space L]
    (X : Scheme.{u}) [IrreducibleSpace X] :
    Module.Finite L ((largeCoefficientGlobalCohomology L X 0).obj
      (SheafOfModules.unit.{u, u + 1, u + 1} (largeCoefficientRing X L))) :=
  Module.Finite.equiv (irreducibleCoefficientUnitHZeroLinearEquiv L X).symm

theorem irreducibleCoefficientUnitHZero_finrank
    (L : Type u) [Field L] [TopologicalSpace L] [IsTopologicalRing L] [T2Space L]
    (X : Scheme.{u}) [IrreducibleSpace X] :
    Module.finrank L ((largeCoefficientGlobalCohomology L X 0).obj
      (SheafOfModules.unit.{u, u + 1, u + 1} (largeCoefficientRing X L))) = 1 := by
  simpa using (irreducibleCoefficientUnitHZeroLinearEquiv L X).finrank_eq

end Ladic
