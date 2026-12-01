/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeStalkUnitNeighborhood
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! A nonzero rational function admits a uniformizer power times a unit
section on a neighborhood of a DVR point. The unit is constructed from
its stalk. This is the local frame-normalization step for the geometric
restriction kernel. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry

theorem nativeRationalFunction_dvrUnitNeighborhood {X : Scheme} [IsIntegral X]
    (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)]
    (π : X.presheaf.stalk x) (hπ : Irreducible π)
    (f : X.functionField) (hf : f ≠ 0) :
    ∃ (k : ℤ) (U : X.Opens) (hx : x ∈ U) (u : Γ(X, U)), IsUnit u ∧
      f = algebraMap (X.presheaf.stalk x) X.functionField
          (X.presheaf.germ U x hx u) *
        algebraMap (X.presheaf.stalk x) X.functionField π ^ k := by
  obtain ⟨k, v, hv⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hf
  obtain ⟨U, hx, u, hu, hg⟩ := nativeStalkUnit_neighborhood (v : X.presheaf.stalk x) v.isUnit
  refine ⟨k, U, hx, u, hu, ?_⟩
  rw [hg]
  simpa only [Units.smul_def, Algebra.smul_def] using hv

end Ladic
