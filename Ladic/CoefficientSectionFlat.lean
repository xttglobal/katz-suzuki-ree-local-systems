/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientPullback
public import Mathlib.Algebra.Module.Torsion.Pi
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section
open CategoryTheory Opposite AlgebraicGeometry
universe u v
namespace Ladic

/-- Continuous functions into a characteristic-zero field are flat over
the integers. The domain need not be nonempty: only additive torsion
freeness, not the characteristic of the function ring, enters the proof. -/
theorem continuousMap_int_flat
    (X : Type u) [TopologicalSpace X]
    (L : Type v) [Field L] [CharZero L]
    [TopologicalSpace L] [IsTopologicalRing L] :
    Module.Flat ℤ C(X, L) := by
  haveI : Module.IsTorsionFree ℤ C(X, L) :=
    Function.Injective.moduleIsTorsionFree
      (fun f : C(X, L) => (f : X → L)) ContinuousMap.coe_injective
      (fun _ _ => rfl)
  infer_instance

/-- The continuous coefficient-ring sections are integer-flat. This
supplies the pointwise flatness input for scalar extension from abelian
sheaves; it does not by itself assert injective preservation. -/
theorem coefficientRing_sections_int_flat
    (X : Scheme.{u}) (L : Type v) [Field L] [CharZero L]
    [TopologicalSpace L] [IsTopologicalRing L] (U : X.ProEtᵒᵖ) :
    Module.Flat ℤ ((coefficientRing X L).obj.obj U) :=
  continuousMap_int_flat U.unop.left L

end Ladic
