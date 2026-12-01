/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicFiniteReductionScalars
public import Ladic.EllAdicFiniteCohomologyPullback
import Ladic.EllAdicFiniteReductionCompatibility
import Ladic.EllAdicRationalRepresentationCompatibility
import all Ladic.EllAdicRationalRepresentation

/-! Degree-one pullback in the small coefficient interfaces. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

def ellAdicIntegralPullbackLinearMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (p : ℕ) [Fact p.Prime] :
    Y.EllAdicCohomology p 1 →ₗ[ℤ_[p]] X.EllAdicCohomology p 1 :=
  ellAdicCohomologyPullbackLinearMap f p 1

private theorem ellAdicIntegralPullbackLinearMap_apply_proof
    {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) [Fact p.Prime]
    (x : Y.EllAdicCohomology p 1) :
    ellAdicIntegralPullbackLinearMap f p x = ellAdicIntegralPullback f p x := rfl

theorem ellAdicIntegralPullbackLinearMap_apply
    {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) [Fact p.Prime]
    (x : Y.EllAdicCohomology p 1) :
    ellAdicIntegralPullbackLinearMap f p x = ellAdicIntegralPullback f p x :=
  ellAdicIntegralPullbackLinearMap_apply_proof f p x

theorem ellAdicHOneReduction_pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (p : ℕ) [Fact p.Prime] (r : ℕ) (x : Y.EllAdicCohomology p 1) :
    ellAdicHOneReduction X p r (ellAdicIntegralPullback f p x) =
      ellAdicFiniteCohomologyPullback f p r 1 (ellAdicHOneReduction Y p r x) :=
  (congrArg (ellAdicHOneReduction X p r)
    (congrArg (fun g => g x) (ellAdicIntegralPullback_eq f p))).trans
    ((congrArg (fun g => g (ellAdicCohomologyPullback f p 1 x))
      (ellAdicHOneReduction_eq X p r)).trans
      ((ellAdicCohomologyPullback_reduction f p r 1 x).trans
        (congrArg (ellAdicFiniteCohomologyPullback f p r 1)
          (congrArg (fun g => g x) (ellAdicHOneReduction_eq Y p r)).symm)))

end Ladic
