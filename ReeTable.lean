/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFibers
import ReeTrace
import Mathlib.FieldTheory.Finite.GaloisField

/-! Katz's defining-field table for the normalized Ree trace function. -/
namespace Ree.DefiningField
open Finset
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
  [Algebra (ZMod 3) K] [FiniteDimensional (ZMod 3) K]
variable (n : ℕ) (φ : AddChar (ZMod 3) ℂ)

noncomputable def traceFrequency (v : ℂ) : ℕ := by
  classical
  exact (univ.filter fun t : K => normalizedTrace n φ t = v).card

private theorem trace_eq_fiber (hq : Fintype.card K = q n) (hp : φ ≠ 0) (t : K) :
    normalizedTrace n φ t = ((fiber (tits (K:=K) n) (1-t)).card : ℂ)-1 := by
  simpa [fiber,fiberMap,tits,iterateFrobenius_def,h,pow_succ,Nat.mul_comm] using katz_ree_trace n hq φ hp t

private theorem traceFrequency_eq (hq : Fintype.card K = q n) (hp : φ ≠ 0) (j : ℕ) :
    traceFrequency (K:=K) n φ ((j : ℂ)-1) = frequency (tits (K:=K) n) j := by
  classical
  unfold traceFrequency frequency
  apply Finset.card_bijective (Equiv.subLeft 1) (Equiv.subLeft 1).bijective
  intro t
  simp only [mem_filter,mem_univ,true_and,trace_eq_fiber n φ hq hp,sub_left_inj,Nat.cast_inj]
  rfl

theorem katz_ree_histogram (hq : Fintype.card K = q n) (hp : φ ≠ 0) :
    let M := traceFrequency (K:=K) n φ
    8*M (-1)+1 = 3*q n ∧ 3*M 0 = q n ∧ 4*M 1 = q n+1 ∧ 24*M 3+3 = q n ∧
      ∀ t : K, normalizedTrace n φ t ∈ ({-1,0,1,3} : Finset ℂ) := by
  classical
  obtain ⟨a,b,c,d⟩ := ree_histogram (K:=K) n hq
  have H := traceFrequency_eq (K:=K) n φ hq hp
  rw [←H 0] at a
  rw [←H 1] at b
  rw [←H 2] at c
  rw [←H 4] at d
  refine ⟨by simpa using a,by simpa using b,by norm_num at c ⊢; exact c,
    by norm_num at d ⊢; exact d,?_⟩
  intro t
  rw [trace_eq_fiber n φ hq hp]
  rcases fiber_sizes (tits (K:=K) n) (tits_square n hq) (1-t) with h|h|h|h <;> norm_num [h]

/-- The concrete field with its field trace and quadratic character. -/
noncomputable abbrev FieldOf (n : ℕ) := GaloisField 3 (2*n+1)

noncomputable local instance (n : ℕ) : Fintype (FieldOf n) := Fintype.ofFinite _
noncomputable local instance (n : ℕ) : DecidableEq (FieldOf n) := Classical.decEq _

theorem definingField_table (hp : φ ≠ 0) :
    let M := traceFrequency (K:=FieldOf n) n φ
    8*M (-1)+1 = 3*q n ∧ 3*M 0 = q n ∧ 4*M 1 = q n+1 ∧ 24*M 3+3 = q n ∧
      ∀ t : FieldOf n, normalizedTrace n φ t ∈ ({-1,0,1,3} : Finset ℂ) := by
  apply katz_ree_histogram n φ _ hp
  rw [←Nat.card_eq_fintype_card]
  exact GaloisField.card 3 _ (by omega)

end Ree.DefiningField
