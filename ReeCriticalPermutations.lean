/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGeometryCharts
import ReeGeometrySemilinear
import Ree.OriginalLaurentFullCriticalCenters

/-! The critical labels are permuted by the original semilinear
coordinate substitution over the common chart field. -/

noncomputable section
namespace Ree.LaurentTower

open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {n : ℕ} (hn : 1 ≤ n) {L : Type} [Field L] [CharP L 3]
variable (tower : Extension n →+* L)

local notation "Labels" => ((FiniteConstants n)ˣ × FiniteConstants n)

abbrev embeddedCriticalCentre (i : Labels) : L :=
  tower (originalExactCriticalCenter hn i.1 i.2 : Extension n)

theorem embeddedCriticalCentre_injective :
    Function.Injective (embeddedCriticalCentre hn tower) := by
  intro i j hij
  apply (originalLaurentFullCriticalCenters hn).2.2.2.2.1
  exact Subtype.ext (tower.injective hij)

theorem embeddedCriticalCentre_roots (s : L)
    (hs : s = tower (originalClusterS n)) :
    ∀ c : L, (descentPhase n s).derivative.eval c = 0 ↔
      ∃ i : Labels, c = embeddedCriticalCentre hn tower i := by
  let f := (descentPhase n (originalFirstClusterS n)).derivative
  let ι : firstField n →+* L := tower.comp (firstField n).subtype
  have he : f.map ι = (descentPhase n s).derivative := by
    dsimp only [f]
    rw [← derivative_map, descentPhase_map, hs]
    rfl
  have properties := originalLaurentFullCriticalCenters hn
  have hf : f ≠ 0 := by
    intro hz
    have hc := properties.2.2.1
    change f.roots.card = _ at hc
    rw [hz, roots_zero, Multiset.card_zero] at hc
    have hq : 1 < q n := by
      unfold q
      exact Nat.one_lt_pow (by omega) (by decide)
    exact (ne_of_gt (Nat.mul_pos (Nat.zero_lt_of_lt hq) (Nat.sub_pos_of_lt hq))) hc.symm
  intro c
  constructor
  · intro hr
    rw [← he] at hr
    obtain ⟨x, rfl⟩ := properties.2.2.2.1.mem_range_of_isRoot hf hr
    have hx : f.eval x = 0 := by
      rw [eval_map_apply] at hr
      exact ι.injective (hr.trans ι.map_zero.symm)
    obtain ⟨η, b, rfl⟩ := properties.2.2.2.2.2.2.1 x hx
    exact ⟨(η, b), rfl⟩
  · rintro ⟨⟨η, b⟩, rfl⟩
    rw [← he]
    change (f.map ι).eval (ι (originalExactCriticalCenter hn η b)) = 0
    rw [eval_map_apply, (properties.2.2.2.2.2.1 η b).1, map_zero]

private theorem semilinearCritical_root (s η : Lˣ) (σ : L ≃+* L)
    (hσ : σ (s : L) = ((η * s : Lˣ) : L)) (hη : η ^ (q n - 1) = 1)
    (c : L) (hc : (descentPhase n (s : L)).derivative.eval c = 0) :
    (descentPhase n (s : L)).derivative.eval ((η : L)^a n * σ c) = 0 := by
  have hcov := congrArg derivative (localStalkCubicCovariance n s η hη)
  let u : L := (((η ^ a n)⁻¹ : Lˣ) : L)
  change ((descentPhase n ((η * s : Lˣ) : L)).comp (C u * X)).derivative =
    (descentPhase n (s : L)).derivative at hcov
  rw [derivative_comp] at hcov
  have hder : (C u * X : L[X]).derivative = C u := by simp
  rw [hder] at hcov
  rw [← hcov, eval_mul, eval_comp, eval_C, eval_mul, eval_C, eval_X]
  have hcancel : u * ((η : L)^a n * σ c) = σ c := by
    dsimp only [u]
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ η.ne_zero), one_mul]
  rw [hcancel]
  have hmap : (descentPhase n (s : L)).derivative.map σ =
      (descentPhase n ((η * s : Lˣ) : L)).derivative := by
    rw [← derivative_map, descentPhase_map]
    exact congrArg (fun z : L => (descentPhase n z).derivative) hσ
  rw [← hmap]
  change u * eval ((σ : L →+* L) c) (map (σ : L →+* L)
    (descentPhase n (s : L)).derivative) = 0
  rw [eval_map_apply, hc, map_zero, mul_zero]

/-- The simultaneous permutation uses the embedded exact critical
centres and the original scaling of the integration coordinate. -/
theorem originalCriticalCentrePermutation (s η : Lˣ) (σ : L ≃+* L)
    (hs : (s : L) = tower (originalClusterS n))
    (hσ : σ (s : L) = ((η * s : Lˣ) : L)) (hη : η ^ (q n - 1) = 1) :
    ∃ π : Equiv.Perm Labels, ∀ i : Labels,
      embeddedCriticalCentre hn tower (π i) =
        (η : L)^a n * σ (embeddedCriticalCentre hn tower i) := by
  classical
  have roots := embeddedCriticalCentre_roots hn tower (s : L) hs
  have target (i : Labels) : ∃ j : Labels, embeddedCriticalCentre hn tower j =
      (η : L)^a n * σ (embeddedCriticalCentre hn tower i) := by
    obtain ⟨j, hj⟩ := (roots _).mp (semilinearCritical_root s η σ hσ hη _
      ((roots _).mpr ⟨i, rfl⟩))
    exact ⟨j, hj.symm⟩
  let f (i : Labels) := Classical.choose (target i)
  have hf (i : Labels) := Classical.choose_spec (target i)
  have inj : Function.Injective f := by
    intro i j hij
    apply embeddedCriticalCentre_injective hn tower
    apply σ.injective
    apply mul_left_cancel₀ (pow_ne_zero _ η.ne_zero)
    exact (hf i).symm.trans ((congrArg (embeddedCriticalCentre hn tower) hij).trans (hf j))
  exact ⟨Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩, hf⟩

end Ree.LaurentTower
