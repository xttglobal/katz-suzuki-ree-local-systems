/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullClosedDifferentialIndex
public import Ree.FullGenericDifferentialZero
public import Ree.MarkedQuotientSchemeDifferentLength

/-! Complete differential branch image of the original full Ree quotient.
The comparison with the original intermediate branch image constructs all
source lifts, treats the generic point and marked branch, and includes n=0. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace

def reeFullDifferentialBranchLocus (n : ℕ) : Set (gluedBaseScheme n) :=
  (reeQuotientCurve n) '' {x | Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x ≠ 0}

theorem reeFullPoint_projection_nonGeneric (n : ℕ) (x : gluedScheme n)
    (hb : reeQuotientCurve n x ≠ genericPoint (gluedBaseScheme n)) :
    gluedCoverMap n x ≠ genericPoint (gluedBaseScheme n) := by
  intro he
  exact hb ((congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f x)
    (reeIntermediateCurve_factor n)).symm.trans
      ((congrArg (reeIntermediateCurve n) he).trans (reeIntermediateCurve_genericPoint n)))

theorem reeFullQuotient_offMarked_differential_zero_iff_intermediate (n : ℕ)
    (x : gluedScheme n)
    (hb : reeQuotientCurve n x ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n x ≠ reeQuotientCurve n (markedPoint n)) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x = 0 ↔
      Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n) (gluedCoverMap n x) = 0 := by
  have hi := reeFullQuotient_offMarked_actual_index_eq_intermediate n x hb hx
  have hp : reeIntermediateCurve n (gluedCoverMap n x) = reeQuotientCurve n x :=
    congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f x) (reeIntermediateCurve_factor n)
  exact (reeFullQuotient_differential_zero_iff_index_one n x hb).trans
    ((congrArg (fun i : ℕ => i = 1) hi).to_iff.trans
      (reeIntermediateOffMarked_stalk_length_zero_iff_index_one n _
        (reeFullPoint_projection_nonGeneric n x hb) (hp.trans_ne hx)).symm)

theorem reeFullDifferentialBranchLocus_nonGeneric (n : ℕ) (b : gluedBaseScheme n)
    (hb : b ∈ reeFullDifferentialBranchLocus n) : b ≠ genericPoint (gluedBaseScheme n) := by
  rintro rfl
  obtain ⟨x, hx, he⟩ := hb
  have hg := reeQuotientCurve_eq_generic_of_map_eq_generic n x he
  exact hx ((congrArg (Ladic.schemeStalkDifferentialLength (reeQuotientCurve n)) hg).trans
    (reeFullQuotient_generic_differential_length_zero n))

theorem markedDifferentExponent_pos (n : ℕ) : 0 < markedDifferentExponent n := by
  have hq := q_gt_one n
  have hp := q_pos n
  have hcube : 1 < q n ^ 3 := by nlinarith [sq_nonneg (q n)]
  unfold markedDifferentExponent
  omega

theorem reeFull_marked_mem_differential_branch (n : ℕ) :
    reeQuotientCurve n (markedPoint n) ∈ reeFullDifferentialBranchLocus n := by
  refine ⟨markedPoint n, ?_, rfl⟩
  change Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (markedPoint n) ≠ 0
  rw [reeMarkedQuotient_scheme_differential_length]
  exact_mod_cast (markedDifferentExponent_pos n).ne'

theorem reeFullDifferentialBranchLocus_eq_intermediate (n : ℕ) :
    reeFullDifferentialBranchLocus n = reeIntermediateDifferentialBranchLocus n := by
  ext b
  by_cases hbm : b = reeQuotientCurve n (markedPoint n)
  · subst b
    exact iff_of_true (reeFull_marked_mem_differential_branch n)
      (reeIntermediate_marked_mem_differential_branch n)
  constructor
  · intro hb
    have hbg := reeFullDifferentialBranchLocus_nonGeneric n b hb
    obtain ⟨x, hx, hxb⟩ := hb
    refine ⟨gluedCoverMap n x, ?_, ?_⟩
    · intro hz
      exact hx ((reeFullQuotient_offMarked_differential_zero_iff_intermediate n x
        (hxb.trans_ne hbg) (hxb.trans_ne hbm)).mpr hz)
    · exact (congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f x)
        (reeIntermediateCurve_factor n)).trans hxb
  · intro hb
    have hbg := reeIntermediateDifferentialBranchLocus_nonGeneric n b hb
    obtain ⟨y, hy, hyb⟩ := hb
    obtain ⟨x, hxy⟩ := (gluedCoverMap_surjective n).surj y
    have hxb : reeQuotientCurve n x = b :=
      (congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f x)
        (reeIntermediateCurve_factor n)).symm.trans
          ((congrArg (reeIntermediateCurve n) hxy).trans hyb)
    refine ⟨x, ?_, hxb⟩
    intro hz
    have hmid := (reeFullQuotient_offMarked_differential_zero_iff_intermediate n x
      (hxb.trans_ne hbg) (hxb.trans_ne hbm)).mp hz
    exact hy ((congrArg (Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)) hxy).symm.trans hmid)

theorem reeFull_zero_differential_branch_locus :
    reeFullDifferentialBranchLocus 0 = {reeQuotientCurve 0 (markedPoint 0)} :=
  (reeFullDifferentialBranchLocus_eq_intermediate 0).trans reeIntermediate_zero_differential_branch_locus

theorem reeFull_positive_differential_branch_locus {n : ℕ} (hn : 1 ≤ n) :
    ∃ b : gluedBaseScheme n, b ≠ reeQuotientCurve n (markedPoint n) ∧
      reeFullDifferentialBranchLocus n = {reeQuotientCurve n (markedPoint n), b} := by
  obtain ⟨b, hbm, he⟩ := reeIntermediate_positive_differential_branch_locus hn
  exact ⟨b, hbm, (reeFullDifferentialBranchLocus_eq_intermediate n).trans he⟩

theorem reeFull_differential_branch_card (n : ℕ) :
    (reeFullDifferentialBranchLocus n).ncard = if n = 0 then 1 else 2 := by
  rw [reeFullDifferentialBranchLocus_eq_intermediate]
  exact reeIntermediate_differential_branch_card n

theorem reeFullDifferentialBranchLocus_finite (n : ℕ) :
    (reeFullDifferentialBranchLocus n).Finite :=
  (reeFullDifferentialBranchLocus_eq_intermediate n) ▸ reeIntermediateDifferentialBranchLocus_finite n

end Ree.RationalEquationField
