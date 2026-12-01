/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentCriticalCentersExhaustion
import Ree.PhaseEvaluationRingHom

/- Exhaustion of the derivative in the original Laurent tower, not
merely the newly packaged first-coordinate coefficient field. -/
noncomputable section
namespace Ree.LaurentTower
open Polynomial
set_option autoImplicit false

theorem originalExactCriticalCenter_original_isRoot {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    (descentPhase n (originalClusterS n)).derivative.eval
      ((originalExactCriticalCenter hn eta a : firstField n) : Extension n) = 0 := by
  have hpoly : (descentPhase n (originalFirstClusterS n)).derivative.map (firstField n).subtype =
      (descentPhase n (originalClusterS n)).derivative := by
    have hm := descentPhase_map (firstField n).subtype n (originalFirstClusterS n)
    change (descentPhase n (originalFirstClusterS n)).map (firstField n).subtype =
      descentPhase n (originalClusterS n) at hm
    rw [← derivative_map, hm]
  have he := congrArg (firstField n).subtype (originalExactCriticalCenter_isRoot hn eta a)
  rw [← eval_map_apply, hpoly, map_zero] at he
  exact he

def originalExactCriticalCenterOriginalFinset {n : ℕ} (hn : 1 ≤ n) : Finset (Extension n) := by
  classical
  exact (originalExactCriticalCenterFinset hn).image (firstField n).subtype

theorem originalExactCriticalCenterOriginalFinset_card {n : ℕ} (hn : 1 ≤ n) :
    (originalExactCriticalCenterOriginalFinset hn).card = q n * (q n - 1) := by
  classical
  change ((originalExactCriticalCenterFinset hn).image
    (fun x : firstField n => (x : Extension n))).card = q n * (q n - 1)
  exact (Finset.card_image_of_injective (originalExactCriticalCenterFinset hn)
    (show Function.Injective (fun x : firstField n => (x : Extension n)) from
      Subtype.val_injective)).trans (originalExactCriticalCenterFinset_card hn)

theorem originalCriticalPolynomial_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (descentPhase n (originalClusterS n)).derivative ≠ 0 := by
  have hs : originalClusterS n ≠ 0 := by
    intro he
    exact originalFirstClusterS_ne_zero n (Subtype.ext he)
  have hsecond : (descentPhase n (originalClusterS n)).derivative.derivative ≠ 0 := by
    rw [derivative_two_descentPhase hn]
    exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ hs)) (pow_ne_zero _ X_ne_zero)
  intro he
  exact hsecond (by rw [he, derivative_zero])

theorem originalExactCriticalCenter_original_roots {n : ℕ} (hn : 1 ≤ n) :
    (descentPhase n (originalClusterS n)).derivative.roots =
      (originalExactCriticalCenterOriginalFinset hn).val := by
  classical
  apply roots_eq_of_natDegree_le_card_of_ne_zero _ _ (originalCriticalPolynomial_ne_zero hn)
  · intro x hx
    obtain ⟨c, hc, he⟩ := Finset.mem_image.mp hx
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hc
    rw [← he, ← hp]
    exact originalExactCriticalCenter_original_isRoot hn p.1 p.2
  · rw [originalExactCriticalCenterOriginalFinset_card]
    exact descentPhase_derivative_natDegree_le n (originalClusterS n)

theorem originalExactCriticalCenter_original_exhausts {n : ℕ} (hn : 1 ≤ n) (x : Extension n)
    (hx : (descentPhase n (originalClusterS n)).derivative.eval x = 0) :
    ∃ eta : (FiniteConstants n)ˣ, ∃ a : FiniteConstants n,
      x = ((originalExactCriticalCenter hn eta a : firstField n) : Extension n) := by
  classical
  have hm : x ∈ (descentPhase n (originalClusterS n)).derivative.roots :=
    (mem_roots (originalCriticalPolynomial_ne_zero hn)).mpr hx
  rw [originalExactCriticalCenter_original_roots hn] at hm
  obtain ⟨c, hc, he⟩ := Finset.mem_image.mp hm
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hc
  exact ⟨p.1, p.2, he.symm.trans (congrArg (firstField n).subtype hp.symm)⟩

theorem originalCriticalRoot_original_rootMultiplicity {n : ℕ} (hn : 1 ≤ n) (x : Extension n)
    (hx : (descentPhase n (originalClusterS n)).derivative.eval x = 0) :
    (descentPhase n (originalClusterS n)).derivative.rootMultiplicity x = 1 := by
  classical
  have hm : x ∈ (descentPhase n (originalClusterS n)).derivative.roots :=
    (mem_roots (originalCriticalPolynomial_ne_zero hn)).mpr hx
  rw [← count_roots, originalExactCriticalCenter_original_roots hn]
  rw [originalExactCriticalCenter_original_roots hn] at hm
  exact Multiset.count_eq_one_of_mem (originalExactCriticalCenterOriginalFinset hn).nodup hm

end Ree.LaurentTower
