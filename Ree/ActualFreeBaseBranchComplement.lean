/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullActualBranchProfile
public import Ree.GrossMarkedOrbitFixedLocus

/-! The free open of the full Ree quotient is exactly the complement of its
differential branch image. The fixed locus is scheme theoretic; its
residue-field points, rather than just fixed topological points, detect the
inertia. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem reeMarked_mem_fixedImageSet (n : ℕ) :
    reeQuotientCurve n (markedPoint n) ∈ reeFixedImageSet n := by
  have hb : borelTame n (-1) ≠ 1 := by
    intro he
    have h := congrArg (fun b : BorelGroup n => b.right.val) he
    letI : Fact (2 < 3) := ⟨by decide⟩
    exact CharP.neg_one_ne_one (ReeField n) 3 h
  have hg : matrixGroupBorel n (borelTame n (-1)) ≠ 1 := by
    intro he
    exact hb ((matrixGroupBorel_injective n) (he.trans (map_one (matrixGroupBorel n)).symm))
  apply Set.mem_iUnion.mpr
  exact ⟨⟨matrixGroupBorel n (borelTame n (-1)), hg⟩,
    markedPoint n, markedPoint_mem_reeFixedLocus_borel n (borelTame n (-1)), rfl⟩

theorem reeFixedImageSet_eq_differential_branch (n : ℕ) :
    reeFixedImageSet n = reeFullDifferentialBranchLocus n := by
  ext b
  by_cases hbm : b = reeQuotientCurve n (markedPoint n)
  · subst b
    exact iff_of_true (reeMarked_mem_fixedImageSet n)
      (reeFull_marked_mem_differential_branch n)
  constructor
  · intro hb
    have hbg : b ≠ genericPoint (gluedBaseScheme n) := by
      intro he
      exact reeFixedImageSet_generic_notMem n (he ▸ hb)
    obtain ⟨g, x, hx, hxb⟩ := Set.mem_iUnion.mp hb
    obtain ⟨w, hw⟩ := hx
    let T := reeFixedScheme n g.val
    let K := T.residueField w
    let p : Spec (.of K) ⟶ gluedScheme n :=
      T.fromSpecResidueField w ≫ reeFixedInclusion n g.val
    have hp : p (IsLocalRing.closedPoint K) = x := by
      change reeFixedInclusion n g.val
        (T.fromSpecResidueField w (IsLocalRing.closedPoint K)) = x
      rw [Scheme.fromSpecResidueField_apply]
      exact hw
    have hg : g.val ∈ reeGeometricStabilizer n p := by
      change p ≫ (matrixCurveAction n g.val).hom = p
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun k => T.fromSpecResidueField w ≫ k)
          (equalizer.condition (matrixCurveAction n g.val).hom
            (𝟙 (gluedScheme n)))).trans (by simp only [Category.comp_id]; rfl))
    by_contra hbranch
    have hq : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) = b :=
      (congrArg (reeQuotientCurve n) hp).trans hxb
    have hbot := reeFullGeometricInertia_eq_bot_off_full_branch n p
      (hq.trans_ne hbg) (hq.trans_ne hbm) (hq ▸ hbranch)
    rw [hbot] at hg
    exact g.property (Subgroup.mem_bot.mp hg)
  · intro hb
    have hbg := reeFullDifferentialBranchLocus_nonGeneric n b hb
    obtain ⟨x, hx, hxb⟩ := hb
    let K := (gluedScheme n).residueField x
    let p : Spec (.of K) ⟶ gluedScheme n := (gluedScheme n).fromSpecResidueField x
    have hp : p (IsLocalRing.closedPoint K) = x := Scheme.fromSpecResidueField_apply _ _
    have hq : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) = b :=
      (congrArg (reeQuotientCurve n) hp).trans hxb
    have hbranch : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ∈
        reeFullDifferentialBranchLocus n := by
      exact ⟨x, hx, hxb.trans hq.symm⟩
    have hbot : reeGeometricStabilizer n p ≠ ⊥ := by
      intro he
      have ho : Nat.card (reeGeometricStabilizer n p) = 1 := Subgroup.card_eq_one.mpr he
      exact ((reeFullGeometricInertia_order_one_iff_off_full_branch n p
        (hq.trans_ne hbg) (hq.trans_ne hbm)).mp ho) hbranch
    obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
    have hg' : (g : ReeMatrixGroup n) ≠ 1 := by
      intro he
      exact hg (Subtype.ext he)
    apply Set.mem_iUnion.mpr
    refine ⟨⟨g.val, hg'⟩, x, ?_, hxb⟩
    have hfixed := reeGeometricStabilizer_mem_fixedLocus n p g (IsLocalRing.closedPoint K)
    rw [hp] at hfixed
    exact hfixed

theorem reeFreeBaseOpen_eq_branch_complement (n : ℕ) :
    (reeFreeBaseOpen n : Set (gluedBaseScheme n)) =
      (reeFullDifferentialBranchLocus n)ᶜ := by
  change (reeFixedImageSet n)ᶜ = _
  rw [reeFixedImageSet_eq_differential_branch]

theorem reeFreeBaseOpen_positive_two_punctures {n : ℕ} (hn : 1 ≤ n) :
    ∃ b : gluedBaseScheme n, b ≠ reeQuotientCurve n (markedPoint n) ∧
      (reeFreeBaseOpen n : Set (gluedBaseScheme n)) =
        ({reeQuotientCurve n (markedPoint n), b} : Set (gluedBaseScheme n))ᶜ := by
  obtain ⟨b, hbm, hb⟩ := reeFull_positive_differential_branch_locus hn
  exact ⟨b, hbm, (reeFreeBaseOpen_eq_branch_complement n).trans (congrArg Set.compl hb)⟩

theorem reeFreeBaseOpen_zero_one_puncture :
    (reeFreeBaseOpen 0 : Set (gluedBaseScheme 0)) =
      ({reeQuotientCurve 0 (markedPoint 0)} : Set (gluedBaseScheme 0))ᶜ := by
  rw [reeFreeBaseOpen_eq_branch_complement, reeFull_zero_differential_branch_locus]

end Ree.RationalEquationField
