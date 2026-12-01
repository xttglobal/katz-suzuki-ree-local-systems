/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixPerfect
public import Ree.MatrixCore
public import Ree.BorelSolvable
public import Ladic.PerfectSolvableQuotient

@[expose] public noncomputable section

namespace Ree

open Matrix

theorem matrixNormal_le_borel_eq_bot (n : ℕ) (N : Subgroup (ReeMatrixGroup n))
    [N.Normal] (hle : N ≤ matrixBorelSub n) : N = ⊥ := by
  have hconj : ∀ g ∈ ReeMatrixGroup n,
      ∀ y ∈ N.map (ReeMatrixGroup n).subtype,
        g*y*g⁻¹ ∈ N.map (ReeMatrixGroup n).subtype := by
    intro g hg y hy
    obtain ⟨z, hz, rfl⟩ := hy
    let gg : ReeMatrixGroup n := ⟨g, hg⟩
    exact ⟨gg*z*gg⁻¹, Subgroup.Normal.conj_mem ‹N.Normal› z hz gg, rfl⟩
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  apply Subtype.ext
  apply matrixNormal_le_borel_trivial n hconj
    (N := N.map (ReeMatrixGroup n).subtype) _ (Subgroup.mem_map.mpr ⟨x, hx, rfl⟩)
  rintro y ⟨z, hz, rfl⟩
  exact hle hz

theorem matrixSubgroup_sup_borel_eq_top (n : ℕ) (N : Subgroup (ReeMatrixGroup n))
    (hb : ¬ N ≤ matrixBorelSub n) : N ⊔ matrixBorelSub n = ⊤ := by
  obtain ⟨x, hxN, hxB⟩ : ∃ x ∈ N, x ∉ matrixBorelSub n := by
    by_contra! h
    exact hb h
  have hK : (N ⊔ matrixBorelSub n).map (ReeMatrixGroup n).subtype = ReeMatrixGroup n := by
    apply matrixGroup_eq_of_borel_lt n (Subgroup.map_subtype_le _)
    · rintro y ⟨b, rfl⟩
      exact ⟨matrixGroupBorel n b, Subgroup.mem_sup_right ⟨b, rfl⟩, rfl⟩
    · exact Subgroup.mem_map.mpr ⟨x, Subgroup.mem_sup_left hxN, rfl⟩
    · exact hxB
  apply Subgroup.map_injective (ReeMatrixGroup n).subtype_injective
  rw [hK, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- Simplicity of the concrete generator model for q ≥ 27. -/
theorem matrixGroup_isSimple (n : ℕ) (hn : 1 ≤ n) : IsSimpleGroup (ReeMatrixGroup n) := by
  letI := matrixGroup_nontrivial n
  letI : Group.IsPerfect (ReeMatrixGroup n) := ⟨matrixGroup_perfect n hn⟩
  letI := matrixBorelSub_isSolvable n
  apply IsSimpleGroup.mk
  intro N hN
  by_cases hb : N ≤ matrixBorelSub n
  · exact Or.inl (matrixNormal_le_borel_eq_bot n N hb)
  · exact Or.inr (Ladic.normal_eq_top_of_sup_solvable_eq_top
      (matrixBorelSub n) N (matrixSubgroup_sup_borel_eq_top n N hb))

end Ree
