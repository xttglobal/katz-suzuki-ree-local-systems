/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiberFunctorMonodromyTopology
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import Mathlib.CategoryTheory.Comma.Arrow

/-! The naturality equations cut out a closed subgroup of the product of component
permutation groups. Finite fibers make this group profinite. The argument adapts
Mathlib.CategoryTheory.Galois.Topology (Christian Merten, 2024, Apache 2.0) to
Type-valued functors. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Topology
open scoped Ladic
universe u v w
variable {C : Type u} [Category.{v} C] (F : C ⥤ Type w)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance fiberProfiniteComponentTopology (Y : C) :
    TopologicalSpace (Aut (F.obj Y)) := ⊥
local instance fiberProfiniteComponentDiscrete (Y : C) :
    DiscreteTopology (Aut (F.obj Y)) := ⟨rfl⟩
local instance fiberProfiniteValueTopology (Y : C) : TopologicalSpace (F.obj Y) := ⊥
local instance fiberProfiniteValueDiscrete (Y : C) : DiscreteTopology (F.obj Y) := ⟨rfl⟩

theorem fiberAutEmbedding_range :
    Set.range (fiberAutEmbedding F) =
      ⋂ f : Arrow C, ⋂ x : F.obj f.left,
        {a | (a f.right).hom (F.map f.hom x) = F.map f.hom ((a f.left).hom x)} := by
  ext a
  simp only [Set.mem_range, Set.mem_iInter, Set.mem_setOf_eq]
  constructor
  · rintro ⟨α, rfl⟩ f x
    exact α.hom.naturality_apply f.hom x
  · intro ha
    refine ⟨NatIso.ofComponents a (fun {X Y} f => ?_), rfl⟩
    apply ConcreteCategory.hom_ext
    intro x
    exact ha (Arrow.mk f) x

theorem fiberAutEmbedding_range_isClosed : IsClosed (Set.range (fiberAutEmbedding F)) := by
  rw [fiberAutEmbedding_range]
  apply isClosed_iInter
  intro f
  apply isClosed_iInter
  intro x
  apply isClosed_eq
  · have hc : Continuous (fun a : (∀ Y, Aut (F.obj Y)) => a f.right) :=
      continuous_apply f.right
    have he : Continuous (fun σ : Aut (F.obj f.right) => σ.hom (F.map f.hom x)) :=
      continuous_of_discreteTopology
    exact he.comp hc
  · have hc : Continuous (fun a : (∀ Y, Aut (F.obj Y)) => a f.left) :=
      continuous_apply f.left
    have he : Continuous (fun σ : Aut (F.obj f.left) => F.map f.hom (σ.hom x)) :=
      continuous_of_discreteTopology
    exact he.comp hc

theorem fiberAutEmbedding_isClosedEmbedding : IsClosedEmbedding (fiberAutEmbedding F) where
  eq_induced := rfl
  injective := fiberAutEmbedding_injective F
  isClosed_range := fiberAutEmbedding_range_isClosed F

theorem fiberFunctorAutomorphism_t2 : T2Space (Aut F) :=
  T2Space.of_injective_continuous (fiberAutEmbedding_injective F) continuous_induced_dom

theorem fiberFunctorAutomorphism_totallyDisconnected : TotallyDisconnectedSpace (Aut F) :=
  (fiberAutEmbedding_isClosedEmbedding F).isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

local instance fiberProfiniteComponentFinite [∀ Y, Finite (F.obj Y)] (Y : C) :
    Finite (Aut (F.obj Y)) :=
  Finite.of_injective (fun a : Aut (F.obj Y) => fun x => a.hom x) (by
    intro a b hab
    apply Iso.ext
    exact ConcreteCategory.hom_ext _ _ (congr_fun hab))

theorem fiberFunctorAutomorphism_compact [∀ Y, Finite (F.obj Y)] : CompactSpace (Aut F) :=
  (fiberAutEmbedding_isClosedEmbedding F).compactSpace

def fiberFunctorProfiniteGroup [∀ Y, Finite (F.obj Y)] : ProfiniteGrp := by
  letI := fiberFunctorAutomorphism_compact F
  letI := fiberFunctorAutomorphism_totallyDisconnected F
  exact ProfiniteGrp.of (Aut F)

end Ladic
