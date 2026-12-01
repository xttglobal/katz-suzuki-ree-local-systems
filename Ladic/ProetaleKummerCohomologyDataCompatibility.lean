/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleKummerCohomologyData
public import Ladic.ProetaleKummerPullback
import all Ladic.ProetaleKummerObjects
import all Ladic.ProetaleKummerPullbackData
import all Ladic.ProetaleKummerCohomologyData

public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

private theorem kummerRootsCohomologyPullback_heq_proof {X Y : Scheme.{u}} (f : X ⟶ Y)
    (n i : ℕ) : HEq (kummerRootsCohomologyPullback f n i)
      (proetaleRootsOfUnityCohomologyPullback f n i) := by rfl

theorem kummerRootsCohomologyPullback_heq {X Y : Scheme.{u}} (f : X ⟶ Y)
    (n i : ℕ) : HEq (kummerRootsCohomologyPullback f n i)
      (proetaleRootsOfUnityCohomologyPullback f n i) :=
  kummerRootsCohomologyPullback_heq_proof f n i

private theorem kummerGmCohomologyPullback_heq_proof {X Y : Scheme.{u}} (f : X ⟶ Y)
    (i : ℕ) : HEq (kummerGmCohomologyPullback f i) (proetaleGmCohomologyPullback f i) := by rfl

theorem kummerGmCohomologyPullback_heq {X Y : Scheme.{u}} (f : X ⟶ Y)
    (i : ℕ) : HEq (kummerGmCohomologyPullback f i) (proetaleGmCohomologyPullback f i) :=
  kummerGmCohomologyPullback_heq_proof f i

end Ladic
