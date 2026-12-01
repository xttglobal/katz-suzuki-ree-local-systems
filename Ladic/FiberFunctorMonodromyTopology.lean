/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorFiberMonodromy
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Constructions

/-! The component topology on automorphisms of a set-valued fiber
functor, and continuity of the monodromy quotient of a regular torsor.
The component construction adapts Mathlib.CategoryTheory.Galois.Topology
(Christian Merten, 2024, Apache 2.0) to set-valued functors. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Topology
universe u v w
variable {C : Type u} [Category.{v} C] (F : C ⥤ Type w)

def fiberAutEmbedding : Aut F →* ∀ Y, Aut (F.obj Y) :=
  MonoidHom.mk' (fun α Y => α.app Y) (fun _ _ => rfl)

theorem fiberAutEmbedding_injective : Function.Injective (fiberAutEmbedding F) := by
  intro α β h
  ext Y p
  have hY : α.app Y = β.app Y := congr_fun h Y
  rw [← Iso.app_hom, ← Iso.app_hom, hY]

local instance fiberComponentTopology (Y : C) : TopologicalSpace (Aut (F.obj Y)) := ⊥
local instance fiberComponentDiscrete (Y : C) : DiscreteTopology (Aut (F.obj Y)) := ⟨rfl⟩

abbrev fiberFunctorAutomorphismTopology : TopologicalSpace (Aut F) :=
  TopologicalSpace.induced (fiberAutEmbedding F) inferInstance

scoped instance : TopologicalSpace (Aut F) := fiberFunctorAutomorphismTopology F
open scoped Ladic

theorem fiberAutEmbedding_isInducing : IsInducing (fiberAutEmbedding F) := ⟨rfl⟩

scoped instance : ContinuousMul (Aut F) :=
  (fiberAutEmbedding_isInducing F).continuousMul (fiberAutEmbedding F)

scoped instance : ContinuousInv (Aut F) :=
  (fiberAutEmbedding_isInducing F).continuousInv (fun _ => rfl)

scoped instance : IsTopologicalGroup (Aut F) := ⟨⟩

theorem fiberAut_component_continuous (Y : C) :
    @Continuous (Aut F) (Aut (F.obj Y))
      (fiberFunctorAutomorphismTopology F) ⊥ (fun α => α.app Y) := by
  have he : Continuous (fun α : Aut F => fiberAutEmbedding F α) :=
    continuous_induced_dom
  have hy : Continuous (fun p : (∀ Z, Aut (F.obj Z)) => p Y) :=
    continuous_apply Y
  exact hy.comp he

theorem torsorFiberMonodromy_continuous {G : Type w} [Group G]
    [TopologicalSpace G] (Y : C) (ρ : G →* Aut Y) (p : F.obj Y)
    (he : Function.Bijective (fun g : G => F.map (ρ g).hom p)) :
    Continuous (torsorFiberMonodromy F Y ρ p he) := by
  letI : TopologicalSpace (Aut (F.obj Y)) := ⊥
  letI : DiscreteTopology (Aut (F.obj Y)) := ⟨rfl⟩
  change Continuous ((fun σ : Aut (F.obj Y) =>
    ((torsorFiberEquiv F Y ρ p he).symm (σ.hom p))⁻¹) ∘
      (fun α : Aut F => α.app Y))
  exact continuous_of_discreteTopology.comp (fiberAut_component_continuous F Y)

end Ladic
