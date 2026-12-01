/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerRootTransitionMap
public import Ladic.KummerSheafExact
public import Ladic.CompatiblePrimitiveRoots

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w
namespace Ladic
/-- The power map on the small pro-etale root-of-unity sheaf. -/
def proetaleRootsOfUnityTransition (X : Scheme.{u}) (ℓ r : ℕ) :
    proetaleRootsOfUnity X (ℓ ^ (r + 1)) ⟶ proetaleRootsOfUnity X (ℓ ^ r) :=
  ringRootsOfUnityTransition (proetaleStructureRing X) ℓ r

/-- Universe lifting transports the kernel-sheaf power map. -/
def largeProetaleRootsOfUnityTransition (X : Scheme.{u}) (ℓ r : ℕ) :
    largeProetaleRootsOfUnity X (ℓ ^ (r + 1)) ⟶ largeProetaleRootsOfUnity X (ℓ ^ r) :=
  (largeProetaleRootsOfUnityLiftIso X (ℓ ^ (r + 1))).inv ≫
    (proetaleAbLift X).map (proetaleRootsOfUnityTransition X ℓ r) ≫
      (largeProetaleRootsOfUnityLiftIso X (ℓ ^ r)).hom

/-- The root power map in the universe used by sheaf cohomology. -/
def liftedRootPowerTransition (K : Type u) [Field K] (ℓ r : ℕ) :
    AddCommGrpCat.of (ULift.{u + 1} (Additive (rootsOfUnity (ℓ ^ (r + 1)) K))) ⟶
      AddCommGrpCat.of (ULift.{u + 1} (Additive (rootsOfUnity (ℓ ^ r) K))) :=
  AddCommGrpCat.uliftFunctor.{u + 1, u}.map
    (AddCommGrpCat.ofHom (rootPowerTransition K ℓ r).toAdditive)

end Ladic
