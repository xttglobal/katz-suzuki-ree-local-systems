/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineStructuralAdditiveHOne
public import Ladic.SheafCohomologyOpenTorsors
public import Ladic.AbelianSheafTorsorTransport

/-! Affine-open vanishing for the ambient cohomology presheaf H′.
Restriction uses the structure sheaf of the open subscheme; the
representable Ext argument is supplied by torsor sections. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Restriction
variable (X : Scheme.{u}) (U : X.Opens)

/-- The additive coefficient sheaf on an open subscheme is the open
restriction of the original structural additive sheaf. -/
def structuralAdditiveSheaf_restrictIso :
    U.sheafRestrict.obj (structuralAdditiveSheaf X) ≅
      structuralAdditiveSheaf U.toScheme := Iso.refl _

theorem affineOpen_structuralAdditiveTorsor_nonempty (hU : IsAffineOpen U)
    (P : AbelianSheafTorsor (U.sheafRestrict.obj (structuralAdditiveSheaf X))) :
    Nonempty (P.carrier.obj.obj (op (⊤ : TopologicalSpace.Opens U))) := by
  letI : IsAffine U.toScheme := hU
  exact affine_structuralAdditiveTorsor_nonempty U.toScheme
    (P.restrictIso (structuralAdditiveSheaf_restrictIso X U).symm)

end Restriction

section Representable
variable (X : Scheme.{0}) (U : X.Opens)

/-- Ambient representable-derived H¹ vanishes on every affine open. -/
theorem affineOpen_structureSheaf_HOne_subsingleton (hU : IsAffineOpen U) :
    Subsingleton ((structuralAdditiveSheaf X).H'.{0} 1 U) :=
  sheafRepresentableHOne_subsingleton_of_open_torsors X.toTopCat U
    (structuralAdditiveSheaf X) (affineOpen_structuralAdditiveTorsor_nonempty X U hU)

theorem affineOpen_structureSheaf_HOne_eq_zero (hU : IsAffineOpen U)
    (x : (structuralAdditiveSheaf X).H'.{0} 1 U) : x = 0 := by
  letI := affineOpen_structureSheaf_HOne_subsingleton X U hU
  exact Subsingleton.elim _ _

end Representable

end Ladic
