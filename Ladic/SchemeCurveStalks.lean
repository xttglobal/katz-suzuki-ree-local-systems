/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeDimensionCharts
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

@[expose] public noncomputable section

namespace Ladic

open AlgebraicGeometry TopologicalSpace

universe u

theorem stalkDimension_one_of_ne_generic {X : Scheme.{u}} [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1) (x : X) (hx : x ≠ genericPoint X) :
    ringKrullDim (X.presheaf.stalk x) = 1 := by
  apply le_antisymm
  · exact (le_iSup (fun y : X => ringKrullDim (X.presheaf.stalk y)) x).trans
      ((schemeDimension_eq_iSup_stalk X).symm.le.trans hdim)
  · rw [ringKrullDim_stalk_eq_coheight]
    have hlt : x < (⊤ : X) := by
      change (genericPoint X ⤳ x) ∧ ¬ (x ⤳ genericPoint X)
      exact ⟨genericPoint_specializes x,
        fun h => hx (h.antisymm (genericPoint_specializes x)).eq⟩
    have hp : 0 < Order.coheight x := Order.coheight_pos_of_lt_top hlt
    have hl : (1 : ℕ∞) ≤ Order.coheight x :=
      Order.one_le_iff_ne_zero.mpr (ne_of_gt hp)
    exact_mod_cast hl

theorem discreteStalk_of_regular_of_ne_generic {X : Scheme.{u}} [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1) (x : X) (hx : x ≠ genericPoint X)
    [IsRegularLocalRing (X.presheaf.stalk x)] :
    IsDiscreteValuationRing (X.presheaf.stalk x) := by
  apply IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp
  have h := (IsRegularLocalRing.iff_finrank_cotangentSpace (X.presheaf.stalk x)).mp
    (inferInstance : IsRegularLocalRing (X.presheaf.stalk x))
  rw [stalkDimension_one_of_ne_generic hdim x hx] at h
  exact_mod_cast h

/-- Every local ring of an integral regular curve is a valuation ring,
including the field at the generic point. -/
theorem valuationStalk_of_regular_curve {X : Scheme.{u}} [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1)
    (hregular : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) (x : X) :
    ValuationRing (X.presheaf.stalk x) := by
  by_cases hx : x = genericPoint X
  · subst x
    letI : Field (X.presheaf.stalk (genericPoint X)) := inferInstanceAs (Field X.functionField)
    infer_instance
  · letI := hregular x
    letI := discreteStalk_of_regular_of_ne_generic hdim x hx
    infer_instance

end Ladic
