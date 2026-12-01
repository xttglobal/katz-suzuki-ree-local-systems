/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerConstantCohomology

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic

/-- The constant-sheaf cohomology, packaged as an abelian group. -/
abbrev proetaleConstantCyclicCohomologyGroup (X : Scheme.{u}) (n i : ℕ) : Ab.{u + 1} :=
  AddCommGrpCat.of (Sheaf.H.{u + 1, u + 1}
    ((constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod n)))) i)

/-- The coefficient comparison on the named cohomology object. -/
def constantCyclicRootHOneEquiv
    {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (n : ℕ) (hn : 0 < n) (hnUnit : IsUnit (n : K)) :
    proetaleConstantCyclicCohomologyGroup X n 1 ≃+
      Sheaf.H.{u + 1, u + 1} (largeProetaleRootsOfUnity X n) 1 :=
  proetaleZmodRootCohomologyAddEquiv f n hn hnUnit 1

end Ladic
