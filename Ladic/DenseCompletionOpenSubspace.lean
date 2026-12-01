/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Topology.UniformSpace.AbstractCompletion
public import Mathlib.Topology.Maps.Basic

/-! Restrict a dense uniform embedding to an open-and-closed subspace of
its complete target. This is the topological step needed to pass from
the quotient-field completion to its integer subring. The stalk image
and adic topology are separate algebraic inputs. -/

@[expose] public noncomputable section
namespace Ladic
open Topology
open scoped Topology
variable {X Y : Type*} [UniformSpace X] [UniformSpace Y]

def completionSubspaceRestriction (f : X → Y) (s : Set Y) :
    (f ⁻¹' s) → s := fun x => ⟨f x.val, x.property⟩

theorem completionSubspaceRestriction_denseRange {f : X → Y} {s : Set Y}
    (hf : DenseRange f) (hs : IsOpen s) :
    DenseRange (completionSubspaceRestriction f s) := by
  intro y
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  change y.val ∈ closure ((Subtype.val : s → Y) ''
    Set.range (completionSubspaceRestriction f s))
  have he : (Subtype.val : s → Y) '' Set.range (completionSubspaceRestriction f s) =
      f '' (f ⁻¹' s) := by
    rw [← Set.range_comp]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [he]
  exact hf.subset_closure_image_preimage_of_isOpen hs y.property

theorem completionSubspaceRestriction_isUniformEmbedding {f : X → Y} {s : Set Y}
    (hf : IsUniformEmbedding f) :
    IsUniformEmbedding (completionSubspaceRestriction f s) := by
  apply isUniformEmbedding_subtype_val.of_comp_iff.mp
  change IsUniformEmbedding (f ∘ (Subtype.val : (f ⁻¹' s) → X))
  exact hf.comp isUniformEmbedding_subtype_val

def completionOfOpenClosedSubspace [CompleteSpace Y] [T2Space Y]
    (f : X → Y) (s : Set Y) (hf : IsUniformEmbedding f) (hd : DenseRange f)
    (ho : IsOpen s) (hc : IsClosed s) : AbstractCompletion (f ⁻¹' s) where
  space := s
  coe := completionSubspaceRestriction f s
  uniformStruct := inferInstance
  complete := hc.isComplete.completeSpace_coe
  separation := inferInstance
  isUniformInducing := (completionSubspaceRestriction_isUniformEmbedding hf).isUniformInducing
  dense := completionSubspaceRestriction_denseRange hd ho

end Ladic
