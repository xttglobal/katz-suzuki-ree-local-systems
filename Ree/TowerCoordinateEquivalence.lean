/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuotientCoordinateChange

@[expose] public section

/-! Canonical reversible transport of Ree tower solutions under small changes
of the pole parameter. These are solutions in a given Henselian valued field;
an equivalence of completed covers requires the separate field construction. -/

namespace Ree.CoordinateChange

variable {K Γ : Type*} [Field K] [CharP K 3] [LinearOrderedCommGroupWithZero Γ]

def Admissible (v : Valuation K Γ) (n : ℕ) (S S' : K) : Prop :=
  1 < v S ∧ v (S' - S) ≤ (v S ^ (q n - 2))⁻¹

abbrev Solutions (n : ℕ) (S : K) := {x : Coordinates K // IsSolution n S x}

omit [CharP K 3] in
theorem admissible_valuation (v : Valuation K Γ) {n : ℕ} (hn : 1 ≤ n)
    {S S' : K} (ha : Admissible v n S S') : v S' = v S := by
  have hc : 0 < q n - 2 := by have := q_ge_twentyseven hn; omega
  have he : (v S ^ (q n - 2))⁻¹ < 1 :=
    (inv_lt_one₀ (pow_pos (zero_lt_one.trans ha.1) _)).mpr
      (one_lt_pow₀ ha.1 hc.ne')
  exact v.map_eq_of_sub_lt ((ha.2.trans_lt he).trans ha.1)

omit [CharP K 3] in
theorem admissible_symm (v : Valuation K Γ) {n : ℕ} (hn : 1 ≤ n)
    {S S' : K} (ha : Admissible v n S S') : Admissible v n S' S := by
  have he := admissible_valuation v hn ha
  constructor
  · rw [he]; exact ha.1
  · rw [he, v.map_sub_swap]; exact ha.2

omit [CharP K 3] in
theorem admissible_trans (v : Valuation K Γ) {n : ℕ} (hn : 1 ≤ n)
    {S S' S'' : K} (ha : Admissible v n S S') (hb : Admissible v n S' S'') :
    Admissible v n S S'' := by
  refine ⟨ha.1, ?_⟩
  have hb' := hb.2
  rw [admissible_valuation v hn ha] at hb'
  simpa only [sub_add_sub_cancel] using v.map_add_le hb' ha.2

variable (v : Valuation K Γ) [HenselianLocalRing v.valuationSubring]
    {n : ℕ} (hn : 1 ≤ n) {S S' S'' : K}

include hn

theorem transport_exists (ha : Admissible v n S S') (x : Solutions n S) :
    ∃ y : Solutions n S', Close v y.val x.val := by
  obtain ⟨y, hy, hc, _⟩ := exists_corrected v hn S (S'-S) x.val x.property ha.1 ha.2
  rw [show S + (S'-S) = S' by ring] at hy
  exact ⟨⟨y, hy⟩, hc⟩

noncomputable def transport (ha : Admissible v n S S') (x : Solutions n S) :
    Solutions n S' := Classical.choose (transport_exists v hn ha x)

theorem transport_close (ha : Admissible v n S S') (x : Solutions n S) :
    Close v (transport v hn ha x).val x.val :=
  Classical.choose_spec (transport_exists v hn ha x)

theorem transport_unique (ha : Admissible v n S S') (x : Solutions n S)
    (y : Solutions n S') (hc : Close v y.val x.val) :
    y = transport v hn ha x := by
  apply Subtype.ext
  exact solution_unique v n S' y.val (transport v hn ha x).val y.property
    (transport v hn ha x).property
    (close_trans v hc (close_symm v (transport_close v hn ha x)))

theorem transport_roundtrip (ha : Admissible v n S S')
    (hb : Admissible v n S' S) (x : Solutions n S) :
    transport v hn hb (transport v hn ha x) = x := by
  apply Subtype.ext
  exact solution_unique v n S _ _ (transport v hn hb (transport v hn ha x)).property
    x.property (close_trans v (transport_close v hn hb (transport v hn ha x))
      (transport_close v hn ha x))

/-- Every tower solution is transported, and reverse transport is its inverse. -/
noncomputable def solutionEquiv (ha : Admissible v n S S') :
    Solutions n S ≃ Solutions n S' where
  toFun := transport v hn ha
  invFun := transport v hn (admissible_symm v hn ha)
  left_inv := transport_roundtrip v hn ha (admissible_symm v hn ha)
  right_inv := transport_roundtrip v hn (admissible_symm v hn ha) ha

/-- Composition is independent of the intermediate pole parameter. -/
theorem transport_comp (ha : Admissible v n S S') (hb : Admissible v n S' S'')
    (hc : Admissible v n S S'') (x : Solutions n S) :
    transport v hn hb (transport v hn ha x) = transport v hn hc x := by
  apply transport_unique v hn hc x
  exact close_trans v (transport_close v hn hb (transport v hn ha x))
    (transport_close v hn ha x)

/-- The canonical transport commutes with the explicit wild formulas. -/
theorem transport_wild (ha : Admissible v n S S') (A B C : K)
    (hA : A ^ q n = A) (hB : B ^ q n = B) (hC : C ^ q n = C)
    (x : Solutions n S) :
    (transport v hn ha ⟨wild n A B C x.val,
      wild_solution n S A B C x.val hA hB hC x.property⟩).val =
      wild n A B C (transport v hn ha x).val := by
  apply solution_unique v n S'
  · exact (transport v hn ha _).property
  · exact wild_solution n S' A B C _ hA hB hC (transport v hn ha x).property
  · exact close_trans v (transport_close v hn ha _)
      (close_symm v (wild_close v n A B C (fixed_valuation_le_one v n hA)
        (transport_close v hn ha x)))

/-- The quotient-coordinate lift induces reversible transport of all solutions. -/
theorem quotient_solutionEquiv (S E : K) (hS : 1 < v S) (hE : v E ≤ 1) :
    ∃ u : K, u ^ (q n - 1) = 1 + E / S ^ (q n - 1) ∧ v (u-1) < 1 ∧
      (S*u) ^ (q n - 1) = S ^ (q n - 1) + E ∧
      ∃ e : Solutions n S ≃ Solutions n (S*u),
        ∀ x, Close v (e x).val x.val := by
  obtain ⟨u, hu, hnear, hquot, hbound⟩ := quotient_root_exists v n S E hS hE
  let ha : Admissible v n S (S*u) := ⟨hS, hbound⟩
  exact ⟨u, hu, hnear, hquot, solutionEquiv v hn ha, transport_close v hn ha⟩

end Ree.CoordinateChange
