/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Projective closure of a field-valued finite coordinate tuple. The
scheme is the scheme-theoretic image in projective space, rather than a
relative normalization of its map to a rational quotient. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
variable (ι k : Type u) [Finite ι] [CommRing k]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev finiteProjectiveGrading := MvPolynomial.homogeneousSubmodule ι k

def finiteProjectiveConstant : k →+* finiteProjectiveGrading ι k 0 where
  toFun a := ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem finiteProjectiveConstant_bijective :
    Function.Bijective (finiteProjectiveConstant ι k) := by
  constructor
  · intro a b h
    exact MvPolynomial.C_injective ι k (congrArg Subtype.val h)
  · intro p
    refine ⟨MvPolynomial.coeff 0 p.val, Subtype.ext ?_⟩
    exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous ι).mpr p.property)).symm

def finiteProjectiveConstantEquiv : k ≃+* finiteProjectiveGrading ι k 0 :=
  RingEquiv.ofBijective _ (finiteProjectiveConstant_bijective ι k)

abbrev finiteProjectiveSpace : Scheme.{u} := Proj (finiteProjectiveGrading ι k)

def finiteProjectiveStructure : finiteProjectiveSpace ι k ⟶ Spec (.of k) :=
  Proj.toSpecZero (finiteProjectiveGrading ι k) ≫
    Spec.map (CommRingCat.ofHom (finiteProjectiveConstantEquiv ι k).toRingHom)

instance finiteProjectiveGrading_finiteType :
    Algebra.FiniteType (finiteProjectiveGrading ι k 0) (MvPolynomial ι k) := by
  letI : IsScalarTower k (finiteProjectiveGrading ι k 0) (MvPolynomial ι k) := by
    constructor
    intro a s p
    change (a • (s : MvPolynomial ι k)) * p = a • ((s : MvPolynomial ι k) * p)
    exact smul_mul_assoc a (s : MvPolynomial ι k) p
  exact Algebra.FiniteType.of_restrictScalars_finiteType k
    (finiteProjectiveGrading ι k 0) _

instance finiteProjectiveStructure_isProper : IsProper (finiteProjectiveStructure ι k) := by
  unfold finiteProjectiveStructure
  letI : IsIso (CommRingCat.ofHom (finiteProjectiveConstantEquiv ι k).toRingHom) :=
    ⟨⟨CommRingCat.ofHom (finiteProjectiveConstantEquiv ι k).symm.toRingHom,
      by ext; simp, by ext; simp⟩⟩
  infer_instance

variable {ι k} (E : Type u) [Field E] [Algebra k E]
def projectiveCoordinateEvaluation (v : ι → E) :
    MvPolynomial ι k →+* Γ(Spec (.of E), ⊤) :=
  ((Scheme.ΓSpecIso (.of E)).inv.hom).comp
    (MvPolynomial.eval₂Hom (algebraMap k E) v)

variable (v : ι → E)

theorem projectiveCoordinateEvaluation_irrelevant (i₀ : ι) (h₀ : v i₀ = 1) :
    (HomogeneousIdeal.irrelevant (finiteProjectiveGrading ι k)).toIdeal.map
      (projectiveCoordinateEvaluation (ι := ι) (k := k) E v) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have hm : MvPolynomial.X i₀ ∈
      (HomogeneousIdeal.irrelevant (finiteProjectiveGrading ι k)).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide)
      (MvPolynomial.isHomogeneous_X k i₀)
  have h := Ideal.mem_map_of_mem (projectiveCoordinateEvaluation (ι := ι) (k := k) E v) hm
  simpa only [projectiveCoordinateEvaluation, RingHom.comp_apply,
    MvPolynomial.eval₂Hom_X', h₀, map_one] using h

variable (i₀ : ι) (h₀ : v i₀ = 1)

def projectiveCoordinatePoint : Spec (.of E) ⟶ finiteProjectiveSpace ι k :=
  Proj.fromOfGlobalSections (finiteProjectiveGrading ι k)
    (projectiveCoordinateEvaluation (ι := ι) (k := k) E v)
    (projectiveCoordinateEvaluation_irrelevant (ι := ι) (k := k) E v i₀ h₀)

abbrev projectiveCoordinateClosure : Scheme.{u} :=
  (projectiveCoordinatePoint (ι := ι) (k := k) E v i₀ h₀).image

def projectiveCoordinateClosureStructure : projectiveCoordinateClosure (ι := ι) (k := k) E v i₀ h₀ ⟶
    Spec (.of k) :=
  (projectiveCoordinatePoint (ι := ι) (k := k) E v i₀ h₀).imageι ≫ finiteProjectiveStructure ι k

theorem projectiveCoordinateClosure_proper :
    IsProper (projectiveCoordinateClosureStructure (ι := ι) (k := k) E v i₀ h₀) := by
  unfold projectiveCoordinateClosureStructure
  infer_instance

theorem projectiveCoordinateClosure_dense :
    IsDominant (projectiveCoordinatePoint (ι := ι) (k := k) E v i₀ h₀).toImage := by
  infer_instance

theorem projectiveCoordinateClosure_factor :
    (projectiveCoordinatePoint (ι := ι) (k := k) E v i₀ h₀).toImage ≫
      (projectiveCoordinatePoint (ι := ι) (k := k) E v i₀ h₀).imageι =
        projectiveCoordinatePoint (ι := ι) (k := k) E v i₀ h₀ :=
  Scheme.Hom.toImage_imageι _

end Ladic
