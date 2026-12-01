/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentCriticalCenterSeparation
import Ree.OriginalLaurentExactCriticalCenterSimple
import Ree.PhaseDerivativeDegreeBound
import Mathlib.Algebra.Polynomial.Splits

/- All q(q-1) source centres are distinct, simple and exhaust the
critical polynomial. The polynomial splits already in firstField. -/
noncomputable section
namespace Ree.LaurentTower
open Polynomial
set_option autoImplicit false

def originalExactCriticalCenterFinset {n : ℕ} (hn : 1 ≤ n) : Finset (firstField n) := by
  classical
  exact Finset.univ.image (fun p : (FiniteConstants n)ˣ × FiniteConstants n =>
    originalExactCriticalCenter hn p.1 p.2)

theorem originalExactCriticalCenterFinset_card {n : ℕ} (hn : 1 ≤ n) :
    (originalExactCriticalCenterFinset hn).card = q n * (q n - 1) := by
  classical
  rw [originalExactCriticalCenterFinset,
    Finset.card_image_of_injective _ (originalExactCriticalCenter_pair_injective hn),
    Finset.card_univ, Fintype.card_prod, Fintype.card_units, finiteConstants_card]
  exact Nat.mul_comm _ _

theorem originalExactCriticalCenter_roots {n : ℕ} (hn : 1 ≤ n) :
    (descentPhase n (originalFirstClusterS n)).derivative.roots =
      (originalExactCriticalCenterFinset hn).val := by
  classical
  let P := (descentPhase n (originalFirstClusterS n)).derivative
  have hP : P ≠ 0 := by
    intro he
    have hs := originalExactCriticalCenter_secondDerivative_ne_zero hn 1 0
    change P.derivative.eval (originalExactCriticalCenter hn 1 0) ≠ 0 at hs
    simp only [he, derivative_zero, eval_zero] at hs
    exact hs rfl
  apply roots_eq_of_natDegree_le_card_of_ne_zero _ _ hP
  · intro x hx
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hx
    rw [← hp]
    exact originalExactCriticalCenter_isRoot hn p.1 p.2
  · rw [originalExactCriticalCenterFinset_card]
    exact descentPhase_derivative_natDegree_le n (originalFirstClusterS n)

theorem originalExactCriticalCenter_splits {n : ℕ} (hn : 1 ≤ n) :
    (descentPhase n (originalFirstClusterS n)).derivative.Splits := by
  let P := (descentPhase n (originalFirstClusterS n)).derivative
  have hc : P.roots.card = q n * (q n - 1) := by
    rw [originalExactCriticalCenter_roots hn]
    exact originalExactCriticalCenterFinset_card hn
  have hdegree : P.natDegree = q n * (q n - 1) :=
    le_antisymm (descentPhase_derivative_natDegree_le n (originalFirstClusterS n))
      (hc ▸ card_roots' P)
  exact splits_iff_card_roots.mpr (hc.trans hdegree.symm)

theorem originalExactCriticalCenter_exhausts {n : ℕ} (hn : 1 ≤ n) (x : firstField n)
    (hx : (descentPhase n (originalFirstClusterS n)).derivative.eval x = 0) :
    ∃ eta : (FiniteConstants n)ˣ, ∃ a : FiniteConstants n,
      x = originalExactCriticalCenter hn eta a := by
  classical
  let P := (descentPhase n (originalFirstClusterS n)).derivative
  have hP : P ≠ 0 := by
    intro he
    have hs := originalExactCriticalCenter_secondDerivative_ne_zero hn 1 0
    change P.derivative.eval (originalExactCriticalCenter hn 1 0) ≠ 0 at hs
    simp only [he, derivative_zero, eval_zero] at hs
    exact hs rfl
  have hm : x ∈ P.roots := (mem_roots hP).mpr hx
  rw [originalExactCriticalCenter_roots hn] at hm
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hm
  exact ⟨p.1, p.2, hp.symm⟩

end Ree.LaurentTower
