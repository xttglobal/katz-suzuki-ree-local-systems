/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.StableValuationUniqueness
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

@[expose] public section

namespace Ladic

variable (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- A Galois-stable valuation ring is exactly the integral elements over
its base restriction, with the given scalar-tower algebra structure. -/
theorem stable_valuation_isIntegral_iff (B : ValuationSubring K) (A : ValuationSubring L)
    [Algebra B L] [IsScalarTower B K L]
    (hB : A.comap (algebraMap K L) = B) (hA : A.decompositionSubgroup K = ⊤) (x : L) :
    IsIntegral B x ↔ x ∈ A := by
  subst B
  constructor
  · intro hx
    have he : algebraMap (A.comap (algebraMap K L)) L =
        A.subtype.comp (valuationBaseMap K A) :=
      IsScalarTower.algebraMap_eq (A.comap (algebraMap K L)) K L
    change (algebraMap (A.comap (algebraMap K L)) L).IsIntegralElem x at hx
    rw [he] at hx
    have hi : IsIntegral A x := hx.of_comp
    have hv : A.valuation.Integers A :=
      ⟨Subtype.val_injective, A.valuation_le_one,
        fun y hy => ⟨⟨y, A.mem_of_valuation_le_one y hy⟩, rfl⟩⟩
    exact (A.valuation_le_one_iff x).mp (hv.isIntegral_iff_v_le_one.mp hi)
  · intro hx
    change (algebraMap (A.comap (algebraMap K L)) L).IsIntegralElem x
    rw [IsScalarTower.algebraMap_eq (A.comap (algebraMap K L)) K L]
    exact stable_valuation_isIntegral K A hA ⟨x, hx⟩

theorem stable_valuation_isIntegralClosure (B : ValuationSubring K) (A : ValuationSubring L)
    [Algebra B L] [IsScalarTower B K L]
    (hB : A.comap (algebraMap K L) = B) (hA : A.decompositionSubgroup K = ⊤) :
    IsIntegralClosure A B L where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    rw [stable_valuation_isIntegral_iff K B A hB hA x]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.property⟩

end Ladic
