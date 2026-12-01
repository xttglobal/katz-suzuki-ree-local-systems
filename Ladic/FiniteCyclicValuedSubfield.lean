/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteValuedSubfield

@[expose] public section

/-! Finite intermediate fields with cyclic ambient value group. Keeping
the intrinsic valuation avoids imposing a new integer normalization. -/

namespace Ladic

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [MulArchimedean Γ] [IsCyclic Γˣ] [Valued K Γ]

/-- Completeness and the nontrivial cyclic value group supply Henselianity
for the restricted valuation on a finite intermediate field. -/
theorem henselian_finite_cyclic_intermediateField
    (B : Type*) [NontriviallyNormedField B] [CompleteSpace B]
    [Algebra B K] [ContinuousSMul B K] (L : IntermediateField B K)
    [FiniteDimensional B L]
    [(Valued.v.comap L.toSubfield.subtype : Valuation L Γ).IsNontrivial] :
    HenselianLocalRing
      (Valued.v.comap L.toSubfield.subtype : Valuation L Γ).valuationSubring := by
  letI : Valued L Γ := valuedSubfield L.toSubfield
  letI : IsUniformAddGroup L := L.toSubfield.toSubring.toAddSubgroup.isUniformAddGroup
  letI : CompleteSpace L := FiniteDimensional.complete B L
  exact henselian_valuationSubring_of_complete L Γ

end Ladic
