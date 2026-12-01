/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleConstantRootSheaf
public import Ladic.KummerRootsCyclicCoefficients
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic

/-- Constant cyclic coefficients identify with the Kummer kernel sheaf
after choosing a primitive root in the separably closed base. -/
def largeProetaleZmodRootSheafIso
    {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (n : ℕ) (hn : 0 < n) (hnUnit : IsUnit (n : K)) :
    (constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod n))) ≅ largeProetaleRootsOfUnity X n :=
  (constantSheaf (ProEt.topology X) Ab.{u + 1}).mapIso
    (liftedZmodRootsOfUnityAddEquiv K n hn hnUnit).toAddCommGrpIso ≪≫
      largeProetaleConstantRootSheafIso f n hn hnUnit

/-- The coefficient identification acts on Mathlib's cohomology in every
degree. This is a same-site comparison. -/
def proetaleZmodRootCohomologyAddEquiv
    {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (n : ℕ) (hn : 0 < n) (hnUnit : IsUnit (n : K)) (i : ℕ) :
    Sheaf.H.{u + 1, u + 1}
      ((constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} (ZMod n)))) i ≃+
      Sheaf.H.{u + 1, u + 1} (largeProetaleRootsOfUnity X n) i :=
  ((Sheaf.functorH.{u + 1, u + 1} (ProEt.topology X) i).mapIso
    (largeProetaleZmodRootSheafIso f n hn hnUnit)).addCommGroupIsoToAddEquiv

end Ladic
