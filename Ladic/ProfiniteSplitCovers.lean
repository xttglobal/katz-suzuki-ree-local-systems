/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SplitOpenCovers
public import Mathlib.Topology.Separation.DisjointCover

@[expose] public section
open TopologicalSpace Set
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Open covers of a profinite space have continuous sections, as in
Bhatt–Scholze Example 2.1.2. -/
theorem hasSplitOpenCovers_of_profinite (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] : HasSplitOpenCovers X := by
  classical
  intro ι U hU hc
  have hcover : IsOpenCover (fun i => (⟨U i, hU i⟩ : Opens X)) :=
    IsOpenCover.of_sets hU (Set.eq_univ_iff_forall.mpr (fun x => Set.mem_iUnion.mpr (hc x)))
  obtain ⟨n, W, hsub, hw, hd⟩ := hcover.exists_finite_nonempty_disjoint_clopen_cover
  choose r hr using fun j => (hsub j).2
  have hv (x : X) : ∃ j, x ∈ W j := Set.mem_iUnion.mp (hw (Set.mem_univ x))
  let idx (x : X) := (hv x).choose
  have hidx (x : X) : x ∈ W (idx x) := (hv x).choose_spec
  have heq (j : Fin n) (x : X) (hx : x ∈ W j) : idx x = j := by
    by_contra hn
    exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hd hn)) (hidx x) hx
  let s (x : X) : Σ i, U i := ⟨r (idx x), ⟨x, hr _ (hidx x)⟩⟩
  refine ⟨s, ?_, fun _ => rfl⟩
  apply continuous_of_continuousOn_iUnion_of_isOpen (s := fun j => (W j : Set X))
  · intro j
    rw [continuousOn_iff_continuous_restrict]
    change Continuous (fun x : W j => s x)
    have hh : (fun x : W j => s x) =
        (fun x : W j => (⟨r j, ⟨x.1, hr j x.2⟩⟩ : Σ i, U i)) := by
      funext x
      apply Sigma.ext (congrArg r (heq j x.1 x.2))
      exact (Subtype.heq_iff_coe_eq (fun y => by
        change y ∈ U (r (idx x.1)) ↔ y ∈ U (r j)
        rw [heq j x.1 x.2])).mpr rfl
    rw [hh]
    exact continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)
  · exact fun j => (W j).isOpen
  · exact Set.eq_univ_iff_forall.mpr (fun x => Set.mem_iUnion.mpr (hv x))

end Ladic
