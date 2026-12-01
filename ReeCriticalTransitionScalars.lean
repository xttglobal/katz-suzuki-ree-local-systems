/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCriticalPermutations

/-! Normalized scales and the Artin–Schreier constants in transitions of
the exact critical charts. -/

noncomputable section
namespace Ree.LaurentTower

open Ladic Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {L : Type} [Field L] [CharP L 3]
variable (n : ℕ) (σ : L ≃+* L) (s η : Lˣ)
variable (hσ : σ (s : L) = ((η * s : Lˣ) : L)) (hη : η ^ (q n - 1) = 1)

include hσ hη

/-- Comparing the same normalized quadratic term after semilinear
substitution forces precisely the two possible signs on the Gauss variable. -/
theorem originalCriticalTransitionScale (c c' b b' : L)
    (hc : c' = (η : L)^a n * σ c)
    (hb : (s : L)^(3 * h n + 2) * c^(m n - 2) * b^2 = -1)
    (hb' : (s : L)^(3 * h n + 2) * c'^(m n - 2) * b'^2 = -1) :
    b' = (η : L)^a n * σ b ∨ b' = -((η : L)^a n * σ b) := by
  let H := 3 * h n + 2
  have hpower : (η : L) ^ (a n * m n) = (η : L) ^ H := by
    have ht : η ^ (e n * a n) = η := by
      rw [e_mul_a_sub, pow_succ, mul_comm (q n) (q n - 1), pow_mul, hη, one_pow, one_mul]
    have hm : a n * m n = (e n * a n) * H := by
      unfold m H
      ac_rfl
    rw [hm, pow_mul, ← Units.val_pow_eq_pow_val, ht]
  have h2 : 2 ≤ m n := by
    have he : 0 < e n := e_pos n
    have hh : 0 < h n := h_pos n
    unfold m
    calc
      2 ≤ 3 * h n + 2 := by omega
      _ = 1 * (3 * h n + 2) := by rw [one_mul]
      _ ≤ e n * (3 * h n + 2) := Nat.mul_le_mul_right _ he
  have hnorm : (s : L)^H * c'^(m n - 2) * ((η : L)^a n * σ b)^2 = -1 := by
    have h := congrArg σ hb
    simp only [map_mul, map_pow, hσ, Units.val_mul, map_neg, map_one] at h
    have hm : ((η : L)^a n)^(m n - 2) * ((η : L)^a n)^2 = (η : L)^H := by
      rw [← pow_add, Nat.sub_add_cancel h2, ← pow_mul, hpower]
    rw [hc, mul_pow, mul_pow]
    calc
      _ = (((η : L)^a n)^(m n - 2) * ((η : L)^a n)^2) *
            ((s : L)^H * (σ c)^(m n - 2) * (σ b)^2) := by ring
      _ = (((η : L) * (s : L))^H * (σ c)^(m n - 2)) * (σ b)^2 := by
        rw [hm, mul_pow]
        ring
      _ = -1 := h
  have ha : (s : L)^H * c'^(m n - 2) ≠ 0 := by
    intro hz
    change (s : L)^H * c'^(m n - 2) * b'^2 = -1 at hb'
    rw [hz, zero_mul] at hb'
    exact (neg_ne_zero.mpr one_ne_zero) hb'.symm
  have heq : b'^2 = ((η : L)^a n * σ b)^2 := by
    apply mul_left_cancel₀ ha
    exact hb'.trans hnorm.symm
  exact sq_eq_sq_iff_eq_or_eq_neg.mp heq

/-- The critical value of the phase is equivariant under the semilinear
action, including its tame multiplier. -/
theorem originalCriticalTransitionValue (c c' : L)
    (hc : c' = (η : L)^a n * σ c) :
    σ ((descentPhase n (s : L)).eval c) = (descentPhase n (s : L)).eval c' := by
  have h := congrArg (eval c') (localStalkCubicCovariance n s η hη)
  rw [eval_comp, eval_mul, eval_C, eval_X] at h
  have hc' : (((η ^ a n)⁻¹ : Lˣ) : L) * c' = σ c := by
    rw [hc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ η.ne_zero), one_mul]
  rw [hc'] at h
  have hmap : (descentPhase n (s : L)).map (σ : L →+* L) =
      descentPhase n ((η * s : Lˣ) : L) := by
    rw [descentPhase_map]
    exact congrArg (descentPhase n) hσ
  rw [← hmap] at h
  change eval ((σ : L →+* L) c) ((descentPhase n (s : L)).map σ) = _ at h
  rw [eval_map_apply] at h
  exact h

/-- Any two scalar shifts of matching critical values differ by a cubic
deck translation. -/
theorem originalCriticalTransitionCubicShift (c c' θ θ' : L)
    (hc : c' = (η : L)^a n * σ c)
    (hθ : θ^3 - θ = (descentPhase n (s : L)).eval c)
    (hθ' : θ'^3 - θ' = (descentPhase n (s : L)).eval c') :
    σ θ - θ' = 0 ∨ σ θ - θ' = 1 ∨ σ θ - θ' = -1 := by
  have he : (σ θ)^3 - σ θ = θ'^3 - θ' := by
    rw [hθ', ← originalCriticalTransitionValue n σ s η hσ hη c c' hc, ← hθ,
      map_sub, map_pow]
  let t := σ θ - θ'
  have ht : t^3 - t = 0 := by
    dsimp only [t]
    rw [sub_pow_char]
    linear_combination he
  have hprod : t * (t - 1) * (t + 1) = 0 := by
    calc
      _ = t^3 - t := by ring
      _ = 0 := ht
  rcases mul_eq_zero.mp hprod with hh | hh
  · rcases mul_eq_zero.mp hh with hz | hz
    · exact Or.inl hz
    · exact Or.inr (Or.inl (sub_eq_zero.mp hz))
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hh))

/-- The quadratic-root coordinate has a two-sheet transition; the tame
multiplier acts before taking the sign. -/
theorem originalCriticalTransitionSheet (c c' z z' : L)
    (hc : c' = (η : L)^a n * σ c)
    (hz : z^2 = (s : L) * c)
    (hz' : z'^2 = (s : L) * c') :
    σ z = (η ^ (a n * ((e n - 1) / 2)) : Lˣ).val * z' ∨
      σ z = -((η ^ (a n * ((e n - 1) / 2)) : Lˣ).val * z') := by
  let ξ := η ^ (a n * ((e n - 1) / 2))
  have hm : (ξ : L)^2 * (η : L)^a n = (η : L) := by
    have hu : ξ^2 * η^a n = η := by
      rw [localStalkKummerCovariance n η hη]
      group
    exact_mod_cast congrArg (fun u : Lˣ => (u : L)) hu
  have he : (σ z)^2 = ((ξ : L) * z')^2 := by
    rw [← map_pow, hz, map_mul, hσ, Units.val_mul, mul_pow, hz', hc]
    calc
      _ = (η : L) * ((s : L) * σ c) := by ring
      _ = ((ξ : L)^2 * (η : L)^a n) * ((s : L) * σ c) := by rw [hm]
      _ = _ := by ring
  exact sq_eq_sq_iff_eq_or_eq_neg.mp he

end Ree.LaurentTower

namespace Ree.LaurentTower
open Polynomial

/-- Stabilizer action on the full scalar root, transported through the
same field embedding as the polynomial chart. -/
theorem originalEmbeddedCriticalScalarTranslation {n : ℕ} (hn : 1 ≤ n)
    (i : (FiniteConstants n)ˣ × FiniteConstants n)
    {L : Type} [Field L] [CharP L 3] (tower : Extension n →+* L) :
    ∃ lam : FiniteConstants n, lam ≠ 0 ∧ ∃ z : Extension n,
      (tower z)^3 - tower z =
        (descentPhase n (tower (originalClusterS n))).eval (embeddedCriticalCentre hn tower i) ∧
      ∀ (B C : FiniteConstants n) (σ : L ≃+* L),
        (∀ x : Extension n, σ (tower x) = tower (wildAutomorphism n 0 B C x)) →
        σ (tower z) - tower z =
          tower (Ladic.nativeFrobeniusTraceScalar (2 * n + 1)
            (constantEmbedding n (lam * (C + 2 * i.2 ^ h n * B)))) := by
  obtain ⟨lam, hlam, z, hz, ht⟩ := originalCriticalPair_exactCenter_gauge hn i.1 i.2
  refine ⟨lam, hlam, z, ?_, ?_⟩
  · rw [← map_pow, ← map_sub, hz, descentPhase_eval_map]
  · intro B C σ hσ
    rw [hσ, ht, map_add, add_sub_cancel_left]

end Ree.LaurentTower
