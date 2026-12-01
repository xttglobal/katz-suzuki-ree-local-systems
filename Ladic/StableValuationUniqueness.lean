/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.RingTheory.Valuation.RamificationGroup

@[expose] public section

/-! A valuation ring fixed by a finite Galois group is integral over its
restricted base ring. In dimension one this gives uniqueness among
nontrivial valuation rings with the same restriction. -/

namespace Ladic

variable (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]

def valuationBaseMap (A : ValuationSubring L) :
    A.comap (algebraMap K L) →+* A :=
  ((algebraMap K L).comp (A.comap (algebraMap K L)).subtype).codRestrict
    A.toSubring (fun x => x.property)

variable [FiniteDimensional K L] [IsGalois K L]

theorem stable_valuation_isIntegral (A : ValuationSubring L)
    (hA : A.decompositionSubgroup K = ⊤) (x : A) :
    ((algebraMap K L).comp (A.comap (algebraMap K L)).subtype).IsIntegralElem (x : L) := by
  let B := A.comap (algebraMap K L)
  letI : Algebra B A := (valuationBaseMap K A).toAlgebra
  letI : Algebra.IsInvariant B A (A.decompositionSubgroup K) := by
    refine ⟨fun b hb => ?_⟩
    have hf : (b : L) ∈ (⊥ : IntermediateField K L) := by
      apply (IsGalois.mem_bot_iff_fixed _).mpr
      intro σ
      let g : A.decompositionSubgroup K := ⟨σ, by rw [hA]; trivial⟩
      exact congrArg (fun z : A => (z : L)) (hb g)
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hf
    have hm : a ∈ B := by
      change algebraMap K L a ∈ A
      rw [ha]
      exact b.property
    exact ⟨⟨a, hm⟩, Subtype.ext ha⟩
  letI := Algebra.IsInvariant.isIntegral B A (A.decompositionSubgroup K)
  have hi : (valuationBaseMap K A).IsIntegralElem x := Algebra.IsIntegral.isIntegral x
  exact hi.map A.subtype

theorem stable_valuation_le_of_comap_eq (A C : ValuationSubring L)
    (hA : A.decompositionSubgroup K = ⊤)
    (hC : C.comap (algebraMap K L) = A.comap (algebraMap K L)) : A ≤ C := by
  intro x hx
  let B := A.comap (algebraMap K L)
  let f : B →+* C := ((algebraMap K L).comp B.subtype).codRestrict C.toSubring (by
    intro b
    change (b : K) ∈ C.comap (algebraMap K L)
    rw [hC]
    exact b.property)
  have hi : (C.subtype.comp f).IsIntegralElem x := stable_valuation_isIntegral K A hA ⟨x, hx⟩
  have hj : IsIntegral C x := hi.of_comp
  have hv : C.valuation.Integers C :=
    ⟨Subtype.val_injective, C.valuation_le_one,
      fun y hy => ⟨⟨y, C.mem_of_valuation_le_one y hy⟩, rfl⟩⟩
  exact (C.valuation_le_one_iff x).mp (hv.isIntegral_iff_v_le_one.mp hj)

theorem stable_valuation_unique (A C : ValuationSubring L) [Ring.KrullDimLE 1 A]
    (hA : A.decompositionSubgroup K = ⊤)
    (hC : C.comap (algebraMap K L) = A.comap (algebraMap K L)) (hCtop : C ≠ ⊤) :
    C = A :=
  (A.eq_of_le_of_ne_top (stable_valuation_le_of_comap_eq K A C hA hC) hCtop).symm

end Ladic
