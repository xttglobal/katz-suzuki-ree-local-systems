/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicHOneReductionPullback
public import Ladic.AdditiveTorsionTateMapLinear
public import Ladic.ProetaleGmCohomologyPullback
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Rational pullbacks obtained by scalar extension of the integral
cohomology maps. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct

abbrev RationalGmTate (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] :=
  ℚ_[p] ⊗[ℤ_[p]]
    additiveTorsionTate (Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) p

def ellAdicRationalPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (p : ℕ) [Fact p.Prime] :
    RationalEllAdicHOne p Y →ₗ[ℚ_[p]] RationalEllAdicHOne p X :=
  (ellAdicIntegralPullbackLinearMap f p).baseChange ℚ_[p]

theorem ellAdicRationalPullback_tmul {X Y : Scheme.{u}} (f : X ⟶ Y)
    (p : ℕ) [Fact p.Prime] (a : ℚ_[p]) (x : Y.EllAdicCohomology p 1) :
    ellAdicRationalPullback f p (a ⊗ₜ[ℤ_[p]] x) =
      a ⊗ₜ[ℤ_[p]] ellAdicIntegralPullback f p x :=
  (LinearMap.baseChange_tmul (ellAdicIntegralPullbackLinearMap f p) a x).trans
    (congrArg (fun y => a ⊗ₜ[ℤ_[p]] y) (ellAdicIntegralPullbackLinearMap_apply f p x))

def rationalGmTatePullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (p : ℕ) [Fact p.Prime] : RationalGmTate Y p →ₗ[ℚ_[p]] RationalGmTate X p :=
  (additiveTorsionTateLinearMap (proetaleGmCohomologyPullback f 1) p).baseChange ℚ_[p]

theorem rationalGmTatePullback_tmul {X Y : Scheme.{u}} (f : X ⟶ Y)
    (p : ℕ) [Fact p.Prime] (a : ℚ_[p])
    (x : additiveTorsionTate (Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup Y) 1) p) :
    rationalGmTatePullback f p (a ⊗ₜ[ℤ_[p]] x) =
      a ⊗ₜ[ℤ_[p]] additiveTorsionTateMap (proetaleGmCohomologyPullback f 1) p x := rfl

end Ladic
