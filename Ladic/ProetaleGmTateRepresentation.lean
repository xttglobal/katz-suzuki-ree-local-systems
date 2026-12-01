/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleGmH1Automorphism
public import Ladic.AdditiveTorsionTateLinear
public import Mathlib.RepresentationTheory.Basic

/-! A p-adic representation of scheme automorphisms on the Tate module
of H¹(Gm). Each finite coordinate is cohomological pullback by the
inverse automorphism. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]

def proetaleGmTateAutAction :
    Aut X →* (additiveTorsionTate
        (Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) p ≃ₗ[ℤ_[p]]
      additiveTorsionTate
        (Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) p) where
  toFun e := additiveTorsionTateLinearEquiv (proetaleGmH1AutAction X e).toAdd p
  map_one' := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    funext r
    apply Subtype.ext
    change (proetaleGmH1AutAction X 1).toAdd (x.val r).val = (x.val r).val
    rw [map_one]
    rfl
  map_mul' e d := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    funext r
    apply Subtype.ext
    change (proetaleGmH1AutAction X (e * d)).toAdd (x.val r).val =
      (proetaleGmH1AutAction X e).toAdd ((proetaleGmH1AutAction X d).toAdd (x.val r).val)
    rw [map_mul]
    rfl

def proetaleGmTateRepresentation :
    Representation ℤ_[p] (Aut X)
      (additiveTorsionTate
        (Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) p) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (proetaleGmTateAutAction X p)

theorem proetaleGmTateRepresentation_coordinate (e : Aut X)
    (x : additiveTorsionTate
      (Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) p) (r : ℕ) :
    ((proetaleGmTateRepresentation X p e x).val r).val =
      proetaleGmCohomologyPullback e.inv 1 (x.val r).val := rfl

end Ladic
