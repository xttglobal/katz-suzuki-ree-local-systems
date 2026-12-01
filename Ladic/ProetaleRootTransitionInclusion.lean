/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleRootTransitionMaps
public import Ladic.KummerRootTransitionInclusion

/-! The lifted root-power transition commutes with its categorical
kernel inclusion. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u v
namespace Ladic

theorem conjugatedTransition_inclusion {C : Type u} [Category.{v} C]
    {A B A' B' G : C} (e : A ≅ A') (f : B ≅ B')
    (i : A ⟶ G) (j : B ⟶ G) (i' : A' ⟶ G) (j' : B' ⟶ G)
    (t : A ⟶ B) (p : G ⟶ G)
    (he : e.inv ≫ i = i') (hf : f.hom ≫ j' = j)
    (ht : t ≫ j = i ≫ p) :
    (e.inv ≫ t ≫ f.hom) ≫ j' = i' ≫ p := by
  simp only [Category.assoc, hf]
  rw [ht, ← Category.assoc, he]

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] proetaleAbLift

theorem largeProetaleRootsOfUnityTransition_inclusion
    (X : Scheme.{u}) (ℓ r : ℕ) :
    largeProetaleRootsOfUnityTransition X ℓ r ≫
        kernel.ι (largeProetaleMultiplicativePower X (ℓ ^ r)) =
      kernel.ι (largeProetaleMultiplicativePower X (ℓ ^ (r + 1))) ≫
        largeProetaleMultiplicativePower X ℓ := by
  unfold largeProetaleRootsOfUnityTransition
  refine conjugatedTransition_inclusion
    (largeProetaleRootsOfUnityLiftIso X (ℓ ^ (r + 1)))
    (largeProetaleRootsOfUnityLiftIso X (ℓ ^ r))
    ((proetaleAbLift X).map (proetaleRootsOfUnityInclusion X (ℓ ^ (r + 1))))
    ((proetaleAbLift X).map (proetaleRootsOfUnityInclusion X (ℓ ^ r)))
    (kernel.ι (largeProetaleMultiplicativePower X (ℓ ^ (r + 1))))
    (kernel.ι (largeProetaleMultiplicativePower X (ℓ ^ r)))
    ((proetaleAbLift X).map (proetaleRootsOfUnityTransition X ℓ r))
    (largeProetaleMultiplicativePower X ℓ) ?_ ?_ ?_
  · exact PreservesKernel.iso_inv_ι (proetaleAbLift X)
      (proetaleMultiplicativePower X (ℓ ^ (r + 1)))
  · exact (congrArg
      (fun a => a ≫ kernel.ι (largeProetaleMultiplicativePower X (ℓ ^ r)))
      (PreservesKernel.iso_hom (proetaleAbLift X)
        (proetaleMultiplicativePower X (ℓ ^ r)))).trans
      (kernelComparison_comp_ι (proetaleMultiplicativePower X (ℓ ^ r))
        (proetaleAbLift X))
  · exact ((proetaleAbLift X).map_comp
      (proetaleRootsOfUnityTransition X ℓ r)
      (proetaleRootsOfUnityInclusion X (ℓ ^ r))).symm.trans
      ((congrArg (proetaleAbLift X).map
        (ringRootsOfUnityTransition_inclusion (proetaleStructureRing X) ℓ r)).trans
        ((proetaleAbLift X).map_comp
          (proetaleRootsOfUnityInclusion X (ℓ ^ (r + 1)))
          (proetaleMultiplicativePower X ℓ)))

end Ladic
