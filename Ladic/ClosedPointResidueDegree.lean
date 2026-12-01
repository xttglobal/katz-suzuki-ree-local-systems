/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! The canonical residue-field map of a finite-type scheme over an
algebraically closed field is an isomorphism at every closed point. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem closedPoint_residueFieldMap_isIso {K : Type u} [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (x : X) (hx : IsClosed {x}) : IsIso (f.residueFieldMap x) := by
  have hfx : IsClosed ({f x} : Set (Spec (.of K))) := isClosed_singleton
  have hX : IsIso (X.fromSpecResidueField x ≫ f) := by
    rw [← SpecMap_residueFieldIsoBase_inv f x hx]
    infer_instance
  have hY : IsIso ((Spec (.of K)).fromSpecResidueField (f x)) := by
    have h := SpecMap_residueFieldIsoBase_inv (𝟙 (Spec (.of K))) (f x) hfx
    rw [Category.comp_id] at h
    rw [← h]
    infer_instance
  letI := hX
  letI := hY
  have hSpec : IsIso (Spec.map (f.residueFieldMap x)) :=
    IsIso.of_isIso_fac_right (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f x)
  letI := hSpec
  letI : IsIso (Scheme.Spec.map (f.residueFieldMap x).op) := hSpec
  have hop : IsIso (f.residueFieldMap x).op :=
    isIso_of_reflects_iso (f.residueFieldMap x).op Scheme.Spec
  letI := hop
  exact isIso_of_op (f.residueFieldMap x)

theorem closedPoint_residueDegree_eq_one {K : Type u} [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (x : X) (hx : IsClosed {x}) : f.residueDegree x = 1 := by
  letI := closedPoint_residueFieldMap_isIso f x hx
  letI := (f.residueFieldMap x).hom.toAlgebra
  change Module.finrank ((Spec (.of K)).residueField (f x)) (X.residueField x) = 1
  exact Module.finrank_of_bijective_algebraMap
    (ConcreteCategory.bijective_of_isIso (f.residueFieldMap x))

end Ladic
