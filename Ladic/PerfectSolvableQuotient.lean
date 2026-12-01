/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Solvable

@[expose] public noncomputable section

namespace Ladic

/-- A normal subgroup of a perfect group is the whole group if a solvable
subgroup surjects onto its quotient. -/
theorem normal_eq_top_of_sup_solvable_eq_top {G : Type*} [Group G]
    [Group.IsPerfect G] (B N : Subgroup G) [IsSolvable B] [N.Normal]
    (hNB : N ⊔ B = ⊤) : N = ⊤ := by
  let π := QuotientGroup.mk' N
  have hmaptop : Subgroup.map π (⊤ : Subgroup G) = ⊤ := by
    rw [← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)
  have hmapB : Subgroup.map π B = ⊤ := by
    have hh : Subgroup.map π (N ⊔ B) = ⊤ := by rw [hNB, hmaptop]
    simpa only [π, Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq] using hh
  have hsurj : Function.Surjective (π.comp B.subtype) := by
    apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.range_comp, Subgroup.range_subtype, hmapB]
  letI : IsSolvable (G ⧸ N) := solvable_of_surjective hsurj
  have hsub : Subsingleton (G ⧸ N) := by
    rcases subsingleton_or_nontrivial (G ⧸ N) with h | h
    · exact h
    · letI := h
      exact False.elim (Group.IsPerfect.not_isSolvable (G ⧸ N) inferInstance)
  rw [Subgroup.eq_top_iff']
  intro y
  exact (QuotientGroup.eq_one_iff y).mp (hsub.elim _ _)

end Ladic
