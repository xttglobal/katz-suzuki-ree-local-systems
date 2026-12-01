/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicHOnePullbackLaws
public import Mathlib.RepresentationTheory.Basic

/-! Scheme automorphisms act on Mathlib's ell-adic H¹ by Ext-induced
pullback. The action is linear over the p-adic integers. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
variable (p : ℕ) [Fact p.Prime]

/-- Pullback along a scheme isomorphism, with its inverse. -/
def ellAdicHOneIsoPullback {X Y : Scheme.{u}} (e : X ≅ Y) :
    Y.EllAdicCohomology p 1 ≃ₗ[ℤ_[p]] X.EllAdicCohomology p 1 where
  __ := ellAdicCohomologyPullbackLinearMap e.hom p 1
  invFun := ellAdicCohomologyPullback e.inv p 1
  left_inv x := (ellAdicHOnePullback_comp p e.inv e.hom x).symm.trans
    ((congrArg (fun f => ellAdicCohomologyPullback f p 1 x) e.inv_hom_id).trans
      (ellAdicHOnePullback_id p Y x))
  right_inv x := (ellAdicHOnePullback_comp p e.hom e.inv x).symm.trans
    ((congrArg (fun f => ellAdicCohomologyPullback f p 1 x) e.hom_inv_id).trans
      (ellAdicHOnePullback_id p X x))

theorem ellAdicHOneIsoPullback_refl (X : Scheme.{u}) :
    ellAdicHOneIsoPullback p (Iso.refl X) = LinearEquiv.refl ℤ_[p] _ := by
  apply LinearEquiv.ext
  exact ellAdicHOnePullback_id p X

theorem ellAdicHOneIsoPullback_trans {X Y Z : Scheme.{u}} (e : X ≅ Y) (d : Y ≅ Z) :
    ellAdicHOneIsoPullback p (e.trans d) =
      (ellAdicHOneIsoPullback p d).trans (ellAdicHOneIsoPullback p e) := by
  apply LinearEquiv.ext
  exact ellAdicHOnePullback_comp p e.hom d.hom

/-- Inverse pullback gives the conventional left action. -/
def ellAdicHOneAutAction (X : Scheme.{u}) :
    Aut X →* (X.EllAdicCohomology p 1 ≃ₗ[ℤ_[p]] X.EllAdicCohomology p 1) where
  toFun e := ellAdicHOneIsoPullback p e.symm
  map_one' := ellAdicHOneIsoPullback_refl p X
  map_mul' e d := by
    apply LinearEquiv.ext
    intro x
    exact ellAdicHOnePullback_comp p e.inv d.inv x

/-- A p-adic representation on the ell-adic cohomology. -/
def ellAdicHOneRepresentation (X : Scheme.{u}) :
    Representation ℤ_[p] (Aut X) (X.EllAdicCohomology p 1) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ellAdicHOneAutAction p X)

theorem ellAdicHOneRepresentation_apply (X : Scheme.{u}) (e : Aut X)
    (x : X.EllAdicCohomology p 1) :
    ellAdicHOneRepresentation p X e x = ellAdicCohomologyPullback e.inv p 1 x := rfl

end Ladic
