/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalCohomologyTatePullback
public import Ladic.ProetaleGmTateRepresentation

/-! Rationalization of the Gm Tate action. Both rational representations are
identified with inverse geometric pullback. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct

def rationalGmTateRepresentation (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] :
    Representation ℚ_[p] (Aut X) (RationalGmTate X p) :=
  (Module.End.baseChangeHom ℤ_[p] ℚ_[p]
    (additiveTorsionTate (Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) p)).toMonoidHom.comp
      (proetaleGmTateRepresentation X p)

theorem ellAdicRationalAutRepresentation_eq_pullback
    (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (e : Aut X) :
    ellAdicRationalAutRepresentation p X e = ellAdicRationalPullback e.inv p := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  exact (ellAdicRationalAutRepresentation_tmul p X e a x).trans
    (ellAdicRationalPullback_tmul e.inv p a x).symm

theorem proetaleGmTateRepresentation_eq_pullback
    (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (e : Aut X) :
    proetaleGmTateRepresentation X p e =
      additiveTorsionTateLinearMap (proetaleGmCohomologyPullback e.inv 1) p := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext r
  apply Subtype.ext
  exact (proetaleGmTateRepresentation_coordinate X p e x r).trans
    (additiveTorsionTateMap_coordinate (proetaleGmCohomologyPullback e.inv 1) p x r).symm

theorem rationalGmTateRepresentation_eq_pullback
    (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (e : Aut X) :
    rationalGmTateRepresentation X p e = rationalGmTatePullback e.inv p :=
  congrArg (LinearMap.baseChange ℚ_[p]) (proetaleGmTateRepresentation_eq_pullback X p e)

end Ladic
