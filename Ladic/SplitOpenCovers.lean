/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Clopen

@[expose] public section
open TopologicalSpace Set
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Every open cover has a continuous section from the space to its disjoint union. -/
def HasSplitOpenCovers (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    ∃ s : X → Σ i, U i, Continuous s ∧ ∀ x, (s x).2.1 = x

/-- Every open cover admits a disjoint clopen refinement with the same index set. -/
def HasClopenRefinements (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    ∃ V : ι → Clopens X, Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (∀ x, ∃ i, x ∈ V i) ∧ ∀ i, (V i : Set X) ⊆ U i

/-- Disjoint clopen refinements express exactly the open-cover section property. -/
theorem hasSplitOpenCovers_iff_clopenRefinements (X : Type u) [TopologicalSpace X] :
    HasSplitOpenCovers X ↔ HasClopenRefinements X := by
  classical
  constructor
  · intro h ι U hU hc
    obtain ⟨s, hs, hsec⟩ := h ι U hU hc
    let V (i : ι) : Clopens X :=
      ⟨s ⁻¹' Set.range (Sigma.mk i), isClopen_range_sigmaMk.preimage hs⟩
    refine ⟨V, ?_, ?_, ?_⟩
    · intro i j hij
      apply (Clopens.coe_disjoint).mp
      rw [Set.disjoint_left]
      rintro x ⟨a, ha⟩ ⟨b, hb⟩
      exact hij (congrArg Sigma.fst (ha.trans hb.symm))
    · intro x
      exact ⟨(s x).1, ⟨(s x).2, Sigma.eta (s x)⟩⟩
    · intro i x hx
      obtain ⟨a, ha⟩ := hx
      have hh : a.1 = x := (congrArg (fun z : Σ i, U i => z.2.1) ha).trans (hsec x)
      exact hh ▸ a.2
  · intro h ι U hU hc
    obtain ⟨V, hd, hv, hsub⟩ := h ι U hU hc
    let idx (x : X) := (hv x).choose
    have hidx (x : X) : x ∈ V (idx x) := (hv x).choose_spec
    have heq (i : ι) (x : X) (hx : x ∈ V i) : idx x = i := by
      by_contra hn
      exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hd hn)) (hidx x) hx
    let s (x : X) : Σ i, U i := ⟨idx x, ⟨x, hsub _ (hidx x)⟩⟩
    refine ⟨s, ?_, fun _ => rfl⟩
    apply continuous_of_continuousOn_iUnion_of_isOpen (s := fun i => (V i : Set X))
    · intro i
      rw [continuousOn_iff_continuous_restrict]
      change Continuous (fun x : V i => s x)
      have hh : (fun x : V i => s x) =
          (fun x : V i => (⟨i, ⟨x.1, hsub i x.2⟩⟩ : Σ i, U i)) := by
        funext x
        apply Sigma.ext (heq i x.1 x.2)
        exact (Subtype.heq_iff_coe_eq (fun y => by
          change y ∈ U (idx x.1) ↔ y ∈ U i
          rw [heq i x.1 x.2])).mpr rfl
      rw [hh]
      exact continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)
    · exact fun i => (V i).isOpen
    · exact Set.eq_univ_iff_forall.mpr (fun x => Set.mem_iUnion.mpr (hv x))

/-- The split-open-cover property passes to closed subspaces. -/
theorem HasSplitOpenCovers.of_isClosedEmbedding {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : HasSplitOpenCovers X)
    (f : Y → X) (hf : Topology.IsClosedEmbedding f) : HasSplitOpenCovers Y := by
  classical
  apply (hasSplitOpenCovers_iff_clopenRefinements Y).mpr
  intro ι U hU hc
  choose W hW hpre using fun i => hf.isInducing.isOpen_iff.mp (hU i)
  let T : Option ι → Set X := fun i => Option.elim i (Set.range f)ᶜ W
  have hT : ∀ i, IsOpen (T i) := by
    intro i
    cases i with
    | none => exact hf.isClosed_range.isOpen_compl
    | some i => exact hW i
  have hTc : ∀ x, ∃ i, x ∈ T i := by
    intro x
    by_cases hx : x ∈ Set.range f
    · obtain ⟨y, rfl⟩ := hx
      obtain ⟨i, hi⟩ := hc y
      exact ⟨some i, show f y ∈ W i from (show y ∈ f ⁻¹' W i from (hpre i).symm ▸ hi)⟩
    · exact ⟨none, hx⟩
  obtain ⟨V, hd, hv, hsub⟩ := (hasSplitOpenCovers_iff_clopenRefinements X).mp hX
    (Option ι) T hT hTc
  let Z (i : ι) : Clopens Y := ⟨f ⁻¹' (V (some i) : Set X),
    (V (some i)).isClopen.preimage hf.continuous⟩
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro i j hij
    apply Clopens.coe_disjoint.mp
    rw [Set.disjoint_left]
    intro y hy hz
    exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hd (fun h => hij (Option.some.inj h)))) hy hz
  · intro y
    obtain ⟨i, hi⟩ := hv (f y)
    cases i with
    | none => exact False.elim ((hsub none hi) ⟨y, rfl⟩)
    | some i => exact ⟨i, hi⟩
  · intro i y hy
    have hh : y ∈ f ⁻¹' W i := hsub (some i) hy
    exact hpre i ▸ hh

end Ladic
