/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.FiniteType

@[expose] public section

/-! The projective line over an arbitrary commutative ring, with proper structure map. -/
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable (R : Type u) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev projectiveLineGrading := MvPolynomial.homogeneousSubmodule Bool R

noncomputable def projectiveLineConstant : R →+* projectiveLineGrading R 0 where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem projectiveLineConstant_bijective : Function.Bijective (projectiveLineConstant R) := by
  constructor
  · intro a b h
    exact MvPolynomial.C_injective Bool R (congrArg Subtype.val h)
  · intro p
    refine ⟨MvPolynomial.coeff 0 p.val, Subtype.ext ?_⟩
    exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous Bool).mpr p.property)).symm

noncomputable def projectiveLineConstantEquiv : R ≃+* projectiveLineGrading R 0 :=
  RingEquiv.ofBijective (projectiveLineConstant R) (projectiveLineConstant_bijective R)

noncomputable def projectiveLine : Scheme.{u} := Proj (projectiveLineGrading R)

noncomputable def projectiveLineStructureMap : projectiveLine R ⟶ Scheme.Spec.obj (.op (.of R)) :=
  Proj.toSpecZero (projectiveLineGrading R) ≫
    Scheme.Spec.map (CommRingCat.ofHom (projectiveLineConstantEquiv R).toRingHom).op

instance projectiveLineGrading_finiteType :
    Algebra.FiniteType (projectiveLineGrading R 0) (MvPolynomial Bool R) := by
  letI : IsScalarTower R (projectiveLineGrading R 0) (MvPolynomial Bool R) := by
    constructor
    intro r s p
    change (r • (s : MvPolynomial Bool R)) * p = r • ((s : MvPolynomial Bool R) * p)
    exact smul_mul_assoc r (s : MvPolynomial Bool R) p
  exact Algebra.FiniteType.of_restrictScalars_finiteType R (projectiveLineGrading R 0) _

instance projectiveLineStructureMap_isProper : IsProper (projectiveLineStructureMap R) := by
  unfold projectiveLineStructureMap
  letI : IsIso (CommRingCat.ofHom (projectiveLineConstantEquiv R).toRingHom) :=
    ⟨⟨CommRingCat.ofHom (projectiveLineConstantEquiv R).symm.toRingHom,
      by ext; simp, by ext; simp⟩⟩
  infer_instance

end Ladic
