/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerCoordinateEquivalence
public import Ladic.PrincipalRootSubfield

@[expose] public section

/-! Recovery of original Ree coordinates inside a Henselian subfield that
contains the corrected coordinates and the quotient error. This provides the
field-generation step once the completed fields have been constructed. -/

namespace Ree.CoordinateChange

variable {K Γ : Type*} [Field K] [CharP K 3] [LinearOrderedCommGroupWithZero Γ]

def InSubfield (L : Subfield K) (x : Coordinates K) : Prop :=
  x.R ∈ L ∧ x.U ∈ L ∧ x.V ∈ L

variable (v : Valuation K Γ) (L : Subfield K)
    [HenselianLocalRing (v.comap L.subtype).valuationSubring]

/-- Recover the old tame parameter by solving for S/S' inside the subfield. -/
theorem parameter_mem_of_quotient_change {n : ℕ} (hn : 1 ≤ n) {S S' E : K}
    (ha : Admissible v n S S') (hquot : S' ^ (q n - 1) = S ^ (q n - 1) + E)
    (hE : v E ≤ 1) (hEL : E ∈ L) (hS'L : S' ∈ L) : S ∈ L := by
  have hback := admissible_symm v hn ha
  have hSv : v S' ≠ 0 := (zero_lt_one.trans hback.1).ne'
  have hS' : S' ≠ 0 := v.ne_zero_iff.mp hSv
  have hpow : S' ^ (q n - 1) ≠ 0 := pow_ne_zero _ hS'
  have hb : v (-E / S' ^ (q n - 1)) < 1 :=
    quotient_error_lt_one v n S' (-E) hback.1 (by simpa only [v.map_neg] using hE)
  have hroot : (S/S') ^ (q n - 1) = 1 + (-E) / S' ^ (q n - 1) := by
    rw [div_pow]
    apply (div_eq_iff hpow).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hpow, hquot]
    ring
  have hc : 0 < q n - 2 := by have := q_ge_twentyseven hn; omega
  have he : (v S' ^ (q n - 2))⁻¹ < 1 :=
    (inv_lt_one₀ (pow_pos (zero_lt_one.trans hback.1) _)).mpr
      (one_lt_pow₀ hback.1 hc.ne')
  have hnear : v (S/S'-1) < 1 := by
    rw [div_sub_one hS', v.map_div]
    exact (div_lt_one₀ (zero_lt_one.trans hback.1)).mpr
      ((hback.2.trans_lt he).trans hback.1)
  have hr : S/S' ∈ L := Ladic.principal_root_mem_subfield v L 3 (2*n+1)
    (q_gt_one n) (L.div_mem (L.neg_mem hEL) (L.pow_mem hS'L _)) hb hroot hnear
  simpa only [div_mul_cancel₀ _ hS'] using L.mul_mem hr hS'L

/-- Once both parameters lie in the subfield, the reverse positive corrections
recover every original coordinate there. Ambient Henselianity is unnecessary. -/
theorem coordinates_mem_of_close {n : ℕ} (hn : 1 ≤ n) {S S' : K}
    (ha : Admissible v n S S') (hSL : S ∈ L) (hS'L : S' ∈ L)
    (x y : Coordinates K) (hx : IsSolution n S x) (hy : IsSolution n S' y)
    (hc : Close v y x) (hyL : InSubfield L y) : InSubfield L x := by
  letI : CharP L 3 := L.subtype.charP Subtype.val_injective 3
  let s : L := ⟨S, hSL⟩
  let s' : L := ⟨S', hS'L⟩
  let yL : Coordinates L := ⟨⟨y.R, hyL.1⟩, ⟨y.U, hyL.2.1⟩, ⟨y.V, hyL.2.2⟩⟩
  have hyLsol : IsSolution n s' yL := by
    refine ⟨?_, ?_, ?_⟩
    · apply Subtype.ext; exact hy.1
    · apply Subtype.ext; exact hy.2.1
    · apply Subtype.ext; exact hy.2.2
  have hlocal : Admissible (v.comap L.subtype) n s' s := admissible_symm v hn ha
  obtain ⟨z, hz⟩ := transport_exists (v.comap L.subtype) hn hlocal ⟨yL, hyLsol⟩
  let zK : Coordinates K := ⟨(z.val.R : K), (z.val.U : K), (z.val.V : K)⟩
  have hzsol : IsSolution n S zK := by
    exact ⟨congrArg (fun a : L => (a : K)) z.property.1,
      congrArg (fun a : L => (a : K)) z.property.2.1,
      congrArg (fun a : L => (a : K)) z.property.2.2⟩
  have hclose : Close v zK y := hz
  have heq := solution_unique v n S zK x hzsol hx
    (close_trans v hclose hc)
  rw [← heq]
  exact ⟨z.val.R.property, z.val.U.property, z.val.V.property⟩

/-- Corrected coordinates and the bounded quotient error recover the old tower
inside any subfield with Henselian restricted valuation ring. -/
theorem tower_recovery_in_subfield {n : ℕ} (hn : 1 ≤ n) {S S' E : K}
    (ha : Admissible v n S S') (hquot : S' ^ (q n - 1) = S ^ (q n - 1) + E)
    (hE : v E ≤ 1) (hEL : E ∈ L)
    (x y : Coordinates K) (hx : IsSolution n S x) (hy : IsSolution n S' y)
    (hc : Close v y x) (hyL : InSubfield L y) : S ∈ L ∧ InSubfield L x := by
  have hS'L : S' ∈ L := by
    rw [← hy.1]
    exact L.sub_mem (L.pow_mem hyL.1 _) hyL.1
  have hSL := parameter_mem_of_quotient_change v L hn ha hquot hE hEL hS'L
  exact ⟨hSL, coordinates_mem_of_close v L hn ha hSL hS'L x y hx hy hc hyL⟩

/-- If the original coordinates generate K over B, no proper Henselian
subfield containing B and the corrected coordinates can remain. -/
theorem eq_top_of_corrected_generators {n : ℕ} (hn : 1 ≤ n) (B : Subfield K)
    (hBL : B ≤ L) {S S' E : K} (ha : Admissible v n S S')
    (hquot : S' ^ (q n - 1) = S ^ (q n - 1) + E) (hE : v E ≤ 1) (hEB : E ∈ B)
    (x y : Coordinates K) (hx : IsSolution n S x) (hy : IsSolution n S' y)
    (hc : Close v y x) (hyL : InSubfield L y)
    (hgen : Subfield.closure ((B : Set K) ∪ {x.R, x.U, x.V}) = ⊤) : L = ⊤ := by
  have hxL := (tower_recovery_in_subfield v L hn ha hquot hE (hBL hEB)
    x y hx hy hc hyL).2
  have hle : Subfield.closure ((B : Set K) ∪ {x.R, x.U, x.V}) ≤ L := by
    apply Subfield.closure_le.mpr
    intro a ha
    rcases ha with ha | ha
    · exact hBL ha
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl
      · exact hxL.1
      · exact hxL.2.1
      · exact hxL.2.2
  rw [hgen] at hle
  exact top_le_iff.mp hle

end Ree.CoordinateChange
