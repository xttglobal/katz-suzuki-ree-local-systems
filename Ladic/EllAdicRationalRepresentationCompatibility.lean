/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicRationalRepresentation
public import Ladic.EllAdicHOneAutomorphism
import all Ladic.EllAdicRationalRepresentation

/-! Verify that the small geometric representation interface preserves the
scalar action, Ext pullback and integral representation. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

private theorem ellAdicIntegralModule_eq_proof (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) :
    ellAdicIntegralModule p X = ellAdicCohomologyModule X p 1 := rfl

theorem ellAdicIntegralModule_eq (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) :
    ellAdicIntegralModule p X = ellAdicCohomologyModule X p 1 :=
  ellAdicIntegralModule_eq_proof p X

private theorem ellAdicIntegralPullback_eq_proof {X Y : Scheme.{u}} (f : X ⟶ Y)
    (p : ℕ) [Fact p.Prime] :
    ellAdicIntegralPullback f p = ellAdicCohomologyPullback f p 1 := rfl

theorem ellAdicIntegralPullback_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    (p : ℕ) [Fact p.Prime] :
    ellAdicIntegralPullback f p = ellAdicCohomologyPullback f p 1 :=
  ellAdicIntegralPullback_eq_proof f p

private theorem ellAdicIntegralAutRepresentation_heq_proof
    (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) :
    HEq (ellAdicIntegralAutRepresentation p X) (ellAdicHOneRepresentation p X) := by
  rfl

theorem ellAdicIntegralAutRepresentation_heq (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) :
    HEq (ellAdicIntegralAutRepresentation p X) (ellAdicHOneRepresentation p X) :=
  ellAdicIntegralAutRepresentation_heq_proof p X

end Ladic
