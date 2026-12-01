/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalLocalFinite
public import Ladic.FiniteDvrMonogenic

/-! The marked local normalization is generated over the base DVR by its
uniformizer w6/w8. Residue surjectivity and finiteness are derived from
the equation field. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

theorem localBaseMap_injective (n : ℕ) :
    Function.Injective (algebraMap (baseValuationRing n) (valuationRing n)) := by
  intro x y he
  apply Subtype.ext
  apply (algebraMap (Base n) (embeddedField n)).injective
  exact congrArg (fun z : valuationRing n => z.val) he

theorem local_scalar_residue_surjective (n : ℕ) (x : valuationRing n) :
    ∃ a : baseValuationRing n,
      x - algebraMap (baseValuationRing n) (valuationRing n) a ∈
        IsLocalRing.maximalIdeal (valuationRing n) := by
  obtain ⟨a, ha⟩ := residueMap_surjective n (IsLocalRing.residue (valuationRing n) x)
  have haA : algebraMap (LaurentTower.Constants n) (Base n) a ∈ baseValuationRing n := by
    rw [← valuationRing_restrict]
    exact geometricConstants_integral n a
  let aA : baseValuationRing n := ⟨_, haA⟩
  have hmap : algebraMap (baseValuationRing n) (valuationRing n) aA = constantIntegralMap n a :=
    Subtype.ext rfl
  refine ⟨aA, ?_⟩
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hmap]
  exact sub_eq_zero.mpr ha.symm

theorem integralUniformizer_adjoin (n : ℕ) :
    Algebra.adjoin (baseValuationRing n) ({integralUniformizer n} : Set (valuationRing n)) = ⊤ :=
  Ladic.finite_dvr_adjoin_uniformizer (localBaseMap_injective n) (integralUniformizer n)
    (maximalIdeal_generated n) (local_scalar_residue_surjective n)

end Ree.RationalEquationField
