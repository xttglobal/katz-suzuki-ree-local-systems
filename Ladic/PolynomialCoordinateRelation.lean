/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.Tactic.Ring

/-! A nonconstant monic polynomial coordinate f(R) gives the monic
irreducible relation f(X)-S over the polynomial S-coordinate ring. -/
@[expose] public noncomputable section
namespace Ladic
open Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def polynomialCoordinateRelation {k : Type*} [CommRing k] (f : k[X]) : k[X][X] :=
  f.map C - C X

theorem polynomialCoordinateRelation_irreducible {k : Type*} [CommRing k] [IsDomain k]
    (f : k[X]) : Irreducible (polynomialCoordinateRelation f) := by
  have he : polynomialCoordinateRelation f = Bivariate.swap (C f - (X : k[X][X])) := by
    simp only [polynomialCoordinateRelation, map_sub, Bivariate.swap_Y, Bivariate.swap_C]
  rw [he, MulEquiv.irreducible_iff]
  have hm : C f - (X : k[X][X]) = (-1 : k[X][X]) * (X - C f) := by ring
  have hu : IsUnit (-1 : k[X][X]) := by
    refine ⟨⟨-1, -1, ?_, ?_⟩, rfl⟩ <;> ring
  rw [hm, irreducible_isUnit_mul hu]
  exact irreducible_X_sub_C f

theorem polynomialCoordinateRelation_monic {k : Type*} [CommRing k] [IsDomain k]
    {f : k[X]} (hf : f.Monic) (hd : 0 < f.degree) :
    (polynomialCoordinateRelation f).Monic := by
  apply (hf.map C).sub_of_left
  exact lt_of_le_of_lt degree_C_le (by
    rw [degree_map_eq_of_injective C_injective]
    exact hd)

theorem polynomialCoordinateRelation_minpoly {k B : Type*} [Field k]
    [CommRing B] [IsDomain B] [Algebra k[X] B] [Module.IsTorsionFree k[X] B]
    {f : k[X]} (hf : f.Monic) (hd : 0 < f.degree) (x : B)
    (hx : aeval x (polynomialCoordinateRelation f) = 0) :
    polynomialCoordinateRelation f = minpoly k[X] x := by
  have hm := polynomialCoordinateRelation_monic hf hd
  have hi : IsIntegral k[X] x := ⟨_, hm, hx⟩
  exact eq_of_monic_of_associated hm (minpoly.monic hi)
    ((minpoly.irreducible hi).associated_of_dvd
      (polynomialCoordinateRelation_irreducible f)
      (minpoly.isIntegrallyClosed_dvd hi hx)).symm

end Ladic
