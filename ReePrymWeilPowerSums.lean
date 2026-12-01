/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-! Positive power sums determine the multiset of nonzero reciprocal
roots, with multiplicity. This makes the Frobenius polynomial obtained
from all extension-field point counts intrinsic. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open Finset Polynomial
variable {E : Type*} [Field E] [CharZero E]

def rootPowerSum (S : Multiset E) (r : ℕ) : E := (S.map (fun a => a^r)).sum

private theorem weighted_powers_unique (U : Finset E) (f : E → E)
    (h : ∀ r : ℕ, ∑ x ∈ U, f x * x^r = 0) : ∀ x ∈ U, f x = 0 := by
  classical
  induction U using Finset.induction_on generalizing f with
  | empty => simp
  | @insert b U hb ih =>
    have kill : ∀ r : ℕ, ∑ x ∈ U, (f x * (x-b)) * x^r = 0 := by
      intro r
      have a := h (r+1)
      have c := h r
      simp only [sum_insert hb,pow_succ] at a c
      calc
        _ = (∑ x ∈ U, f x * (x^r * x)) - (∑ x ∈ U, f x * x^r) * b := by
          rw [sum_mul,← sum_sub_distrib]
          exact sum_congr rfl (fun _ _ => by ring)
        _ = 0 := by linear_combination a - b * c
    have old (x : E) (hx : x ∈ U) : f x = 0 :=
      (mul_eq_zero.mp (ih (fun y => f y * (y-b)) kill x hx)).resolve_right
        (sub_ne_zero.mpr (fun e => hb (e ▸ hx)))
    intro x hx
    rcases mem_insert.mp hx with rfl | hin
    · have z := h 0
      simp only [sum_insert hb,pow_zero,mul_one] at z
      rwa [sum_eq_zero old,add_zero] at z
    · exact old _ hin

open Classical in
private theorem powerSum_on_support (S : Multiset E) (U : Finset E)
    (contains : ∀ x ∈ S, x ∈ U) (r : ℕ) :
    rootPowerSum S r = ∑ x ∈ U, (S.count x : E) * x^r := by
  classical
  rw [rootPowerSum,Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  apply Finset.sum_subset
  · intro x hx; exact contains x (Multiset.mem_toFinset.mp hx)
  · intro x _ hx
    simp [Multiset.count_eq_zero.mpr (fun h => hx (Multiset.mem_toFinset.mpr h))]

theorem rootPowerSum_ext {S T : Multiset E} (snz : 0 ∉ S) (tnz : 0 ∉ T)
    (equal : ∀ r : ℕ, rootPowerSum S (r+1) = rootPowerSum T (r+1)) : S = T := by
  classical
  let U := S.toFinset ∪ T.toFinset
  have sU (x) (hx : x ∈ S) : x ∈ U := mem_union_left _ (Multiset.mem_toFinset.mpr hx)
  have tU (x) (hx : x ∈ T) : x ∈ U := mem_union_right _ (Multiset.mem_toFinset.mpr hx)
  let f (x : E) := ((S.count x : E) - T.count x) * x
  have ident (r : ℕ) : ∑ x ∈ U, f x * x^r = 0 := by
    have e := equal r
    rw [powerSum_on_support S U sU, powerSum_on_support T U tU] at e
    rw [← sub_eq_zero,← sum_sub_distrib] at e
    convert e using 1
    exact sum_congr rfl (fun x _ => by dsimp [f]; rw [pow_succ]; ring)
  apply Multiset.ext.mpr
  intro x
  by_cases hx : x ∈ U
  · have nz : x ≠ 0 := fun e => by
      subst x; exact (mem_union.mp hx).elim (fun z => snz (Multiset.mem_toFinset.mp z))
        (fun z => tnz (Multiset.mem_toFinset.mp z))
    have eq := (mul_eq_zero.mp (weighted_powers_unique U f ident x hx)).resolve_right nz
    exact_mod_cast sub_eq_zero.mp eq
  · rw [Multiset.count_eq_zero.mpr (fun h => hx (sU x h)),Multiset.count_eq_zero.mpr (fun h => hx (tU x h))]

def realizesPowerSums (a : ℕ → E) (S : Multiset E) : Prop :=
  0 ∉ S ∧ ∀ r : ℕ, rootPowerSum S (r+1) = a r

def rootsFromPowerSums (a : ℕ → E) : Multiset E := by
  classical
  exact if h : ∃ S, realizesPowerSums a S then h.choose else 0

theorem rootsFromPowerSums_eq {a : ℕ → E} {S : Multiset E} (h : realizesPowerSums a S) :
    rootsFromPowerSums a = S := by
  classical
  let z : ∃ T, realizesPowerSums a T := ⟨S,h⟩
  rw [rootsFromPowerSums,dif_pos z]
  exact rootPowerSum_ext z.choose_spec.1 h.1 (fun r => (z.choose_spec.2 r).trans (h.2 r).symm)

end Ree.DefiningField.PrymModel
