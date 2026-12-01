/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymCompactPoints

/-! Extension-field points on the original proper curves are counted by
the same equations as the normalized models constructed after extending
constants. No identification of abstract smooth completions is needed. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open Polynomial Ladic
variable (k K : Type) [Field k] [CharP k 3] [Field K] [CharP K 3] [Algebra k K]
local notation "ι" => algebraMap k K

theorem relativeCompactPoints_card [Finite K] (f : k[X]) (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) :
    Nat.card (relativeCompactPoints k K f) = Nat.card (ASPoints (fun x : K => aeval x f)) + 1 := by
  classical
  letI : Fintype K := Fintype.ofFinite _
  rw [← Nat.card_congr (relativeCompactPointsEquiv k K f pos prime), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_option]

theorem relativeCompactPoints_card_baseChange [Finite K] (f : k[X]) (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) :
    Nat.card (relativeCompactPoints k K f) = Nat.card (compactPoints K (f.map ι)) := by
  have deg : (f.map ι).natDegree = f.natDegree := Polynomial.natDegree_map_eq_of_injective (RingHom.injective _) f
  rw [relativeCompactPoints_card k K f pos prime, compactPoints_card K _ (deg.symm ▸ pos) (deg.symm ▸ prime)]
  simp only [Polynomial.eval_map,Polynomial.aeval_def]

theorem prymPhase_map (n : ℕ) (t : k) : (prymPhase n t).map ι = prymPhase n (ι t) := by
  simp [prymPhase,katzPoly,phasePoly,Polynomial.map_comp]

theorem relativePrymPair_counts [Finite K] (n : ℕ) (t : k) :
    Nat.card (relativeCompactPoints k K ((prymPhase n t).comp (X^2))) =
      Nat.card (compactPoints K ((prymPhase n (ι t)).comp (X^2))) ∧
    Nat.card (relativeCompactPoints k K (prymPhase n t)) = Nat.card (compactPoints K (prymPhase n (ι t))) := by
  have mod3 := D_mod_three n
  have pos : 0 < (prymPhase n t).natDegree := by rw [prymPhase_degree]; omega
  have prime : ¬3 ∣ (prymPhase n t).natDegree := by rw [prymPhase_degree,Nat.dvd_iff_mod_eq_zero]; omega
  have pos' : 0 < ((prymPhase n t).comp (X^2)).natDegree := by rw [natDegree_comp,natDegree_X_pow]; omega
  have prime' : ¬3 ∣ ((prymPhase n t).comp (X^2)).natDegree := by rw [natDegree_comp,natDegree_X_pow,prymPhase_degree,Nat.dvd_iff_mod_eq_zero]; omega
  constructor
  · simpa only [Polynomial.map_comp,Polynomial.map_pow,Polynomial.map_X,prymPhase_map] using relativeCompactPoints_card_baseChange k K _ pos' prime'
  · simpa only [prymPhase_map] using relativeCompactPoints_card_baseChange k K _ pos prime
end Ree.DefiningField.PrymModel
