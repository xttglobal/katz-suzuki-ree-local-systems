/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiberFunctorProfiniteTopology
public import Mathlib.Topology.Compactness.Compact

/-! The finite-frame argument needs only finite naturality constraints.
Compactness of the product of finite permutation groups upgrades those
constraints to an automorphism of the entire original fibre functor. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Topology
open scoped Ladic
universe u v w
variable {C : Type u} [Category.{v} C] (F : C ⥤ Type w)
  [∀ Y, Finite (F.obj Y)]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev FiberNaturalityConstraint := Σ f : Arrow C, F.obj f.left

local instance permutationComponentTopology (Y : C) : TopologicalSpace (Aut (F.obj Y)) := ⊥
local instance permutationComponentDiscrete (Y : C) : DiscreteTopology (Aut (F.obj Y)) := ⟨rfl⟩
local instance fiberValueTopology (Y : C) : TopologicalSpace (F.obj Y) := ⊥
local instance fiberValueDiscrete (Y : C) : DiscreteTopology (F.obj Y) := ⟨rfl⟩
local instance permutationComponentFinite (Y : C) : Finite (Aut (F.obj Y)) :=
  Finite.of_injective (fun a : Aut (F.obj Y) => fun x => a.hom x) (by
    intro a b h
    apply Iso.ext
    exact ConcreteCategory.hom_ext _ _ (congr_fun h))

private def fiberNaturalityClosedSet (n : FiberNaturalityConstraint F) :
    Set (∀ Y, Aut (F.obj Y)) :=
  {a | (a n.1.right).hom (F.map n.1.hom n.2) = F.map n.1.hom ((a n.1.left).hom n.2)}

private theorem fiberNaturalityClosedSet_isClosed (n : FiberNaturalityConstraint F) :
    IsClosed (fiberNaturalityClosedSet F n) := by
  apply isClosed_eq
  · exact (continuous_of_discreteTopology
      (f := fun e : Aut (F.obj n.1.right) => e.hom (F.map n.1.hom n.2))).comp
        (continuous_apply n.1.right : Continuous (fun a : ∀ Y, Aut (F.obj Y) => a n.1.right))
  · exact (continuous_of_discreteTopology
      (f := fun e : Aut (F.obj n.1.left) => F.map n.1.hom (e.hom n.2))).comp
        (continuous_apply n.1.left : Continuous (fun a : ∀ Y, Aut (F.obj Y) => a n.1.left))

/-- Finite simultaneous naturality, as supplied by connected frame covers,
gives a whole-category fibre automorphism sending p to q. -/
theorem fiberFunctorAutomorphism_exists_of_finiteFrames
    (Y : C) (p q : F.obj Y)
    (hpatch : ∀ ns : Finset (FiberNaturalityConstraint F),
      ∃ a : ∀ Z, Aut (F.obj Z), (a Y).hom p = q ∧
        ∀ n ∈ ns, (a n.1.right).hom (F.map n.1.hom n.2) =
          F.map n.1.hom ((a n.1.left).hom n.2)) :
    ∃ α : Aut F, α.hom.app Y p = q := by
  classical
  let target : Set (∀ Z, Aut (F.obj Z)) := {a | (a Y).hom p = q}
  have ht : IsClosed target :=
    isClosed_singleton.preimage ((continuous_of_discreteTopology
      (f := fun e : Aut (F.obj Y) => e.hom p)).comp
        (continuous_apply Y : Continuous (fun a : ∀ Z, Aut (F.obj Z) => a Y)))
  have hcompact : IsCompact target := ht.isCompact
  have hf (ns : Finset (FiberNaturalityConstraint F)) :
      (target ∩ ⋂ n ∈ ns, fiberNaturalityClosedSet F n).Nonempty := by
    obtain ⟨a, ha, hn⟩ := hpatch ns
    refine ⟨a, ha, ?_⟩
    simp only [Set.mem_iInter]
    exact hn
  obtain ⟨a, ha, hn⟩ := hcompact.inter_iInter_nonempty
    (fiberNaturalityClosedSet F) (fiberNaturalityClosedSet_isClosed F) hf
  have hnatural {V W : C} (f : V ⟶ W) : F.map f ≫ (a W).hom = (a V).hom ≫ F.map f := by
    apply ConcreteCategory.hom_ext
    intro x
    have h := Set.mem_iInter.mp hn ⟨Arrow.mk f, x⟩
    exact h
  let α : Aut F := NatIso.ofComponents a (fun {V W} f => hnatural f)
  exact ⟨α, ha⟩

/-- Complete distinct frames on a finite collection of original fibres
produce the finite naturality patch. -/
theorem finiteFiberFrames_patch
    (Y : C) (p q : F.obj Y) (ns : Finset (FiberNaturalityConstraint F))
    (S : Finset C) (hY : Y ∈ S)
    (hends : ∀ n ∈ ns, n.1.left ∈ S ∧ n.1.right ∈ S)
    (b : ∀ Z ∈ S, F.obj Z → F.obj Z)
    (hb : ∀ Z (hZ : Z ∈ S), Function.Injective (b Z hZ))
    (hpq : b Y hY p = q)
    (hn : ∀ n (hn : n ∈ ns),
      b n.1.right (hends n hn).2 (F.map n.1.hom n.2) =
        F.map n.1.hom (b n.1.left (hends n hn).1 n.2)) :
    ∃ a : ∀ Z, Aut (F.obj Z), (a Y).hom p = q ∧
      ∀ n ∈ ns, (a n.1.right).hom (F.map n.1.hom n.2) =
        F.map n.1.hom ((a n.1.left).hom n.2) := by
  classical
  let a (Z : C) : Aut (F.obj Z) := if hZ : Z ∈ S then
    (Equiv.ofBijective (b Z hZ) ⟨hb Z hZ, (Finite.injective_iff_surjective).mp (hb Z hZ)⟩).toIso
    else Iso.refl _
  refine ⟨a, ?_, ?_⟩
  · simpa only [a, dif_pos hY, Equiv.toIso_hom_hom_apply, Equiv.ofBijective_apply] using hpq
  · intro n hn'
    simpa only [a, dif_pos (hends n hn').1, dif_pos (hends n hn').2,
      Equiv.toIso_hom_hom_apply, Equiv.ofBijective_apply] using hn n hn'

end Ladic
