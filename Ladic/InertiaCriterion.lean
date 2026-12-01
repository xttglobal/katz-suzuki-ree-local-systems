/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Valuation.RamificationGroup

@[expose] public section

namespace Ladic

/-- Trivial residue action makes the whole decomposition group inertia.
Keeping this kernel argument abstract avoids expanding a concrete field. -/
theorem inertiaSubgroup_eq_top_of_residue_fixed (K : Type*) [Field K]
    {L : Type*} [Field L] [Algebra K L] (A : ValuationSubring L)
    (h : ∀ (σ : A.decompositionSubgroup K) (x : A),
      IsLocalRing.residue A (σ • x) = IsLocalRing.residue A x) :
    A.inertiaSubgroup K = ⊤ := by
  apply top_unique
  intro σ _
  change MulSemiringAction.toRingAut (A.decompositionSubgroup K)
    (IsLocalRing.ResidueField A) σ = 1
  apply RingEquiv.ext
  intro z
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  change σ • IsLocalRing.residue A x = IsLocalRing.residue A x
  rw [← IsLocalRing.ResidueField.residue_smul]
  exact h σ x

end Ladic
