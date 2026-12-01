/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicPullbackScalar
public import Ladic.EllAdicCohomologyModule
public import Ladic.ProetaleCohomologyPullbackNaturality

/-! Geometric pullback on Mathlib's ell-adic cohomology is p-adic linear, in
every degree. Both the cohomology and its scalar action are the existing ones
obtained from the coefficient sheaf. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) [Fact p.Prime]

def ellAdicCohomologyPullback (n : ℕ) :
    Y.EllAdicCohomology p n →+ X.EllAdicCohomology p n :=
  (Sheaf.H.map.{u+1,u+1} (ellAdicInverseImageMap f p) n).comp
    (proetaleCohomologyPullback f
      ((sheafCompose (ProEt.topology Y) AddCommGrpCat.uliftFunctor.{u+1}).obj
        (Y.ellAdicSheaf p)) n)

theorem ellAdicCohomologyPullback_smul (n : ℕ) (a : ℤ_[p])
    (x : Y.EllAdicCohomology p n) :
    ellAdicCohomologyPullback f p n (a • x) =
      a • ellAdicCohomologyPullback f p n x :=
  (proetaleCohomologyPullback_coefficient_square f
    (ellAdicCoefficientScalarAction Y p a) (ellAdicCoefficientScalarAction X p a)
    (ellAdicInverseImageMap f p) (ellAdicInverseImageMap f p)
    (ellAdicInverseImageMap_scalar f p a) n x).symm

/-- Geometric pullback, with its p-adic linearity. -/
def ellAdicCohomologyPullbackLinearMap (n : ℕ) :
    Y.EllAdicCohomology p n →ₗ[ℤ_[p]] X.EllAdicCohomology p n where
  __ := ellAdicCohomologyPullback f p n
  map_smul' := ellAdicCohomologyPullback_smul f p n

end Ladic
