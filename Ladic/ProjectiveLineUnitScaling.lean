/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveLine
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! Diagonal unit scaling on the Proj model of the projective line. The
graded inverse maps construct a projective automorphism. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (R : Type) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Scale the homogeneous coordinate and fix the false coordinate. -/
def projectiveLineUnitPolynomialScale (r : Rˣ) :
    MvPolynomial Bool R →+* MvPolynomial Bool R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun b => if b = true then MvPolynomial.C (r : R) * MvPolynomial.X b
      else MvPolynomial.X b)

theorem projectiveLineUnitPolynomialScale_inv_comp (r : Rˣ) :
    (projectiveLineUnitPolynomialScale R r).comp
      (projectiveLineUnitPolynomialScale R r⁻¹) = RingHom.id (MvPolynomial Bool R) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, projectiveLineUnitPolynomialScale,
      MvPolynomial.eval₂Hom_C, RingHom.id_apply]
  · intro b
    cases b
    · simp [projectiveLineUnitPolynomialScale]
    · have hc : ((r⁻¹ : Rˣ) : R) * (r : R) = 1 := Units.inv_mul r
      simp only [RingHom.comp_apply, projectiveLineUnitPolynomialScale,
        MvPolynomial.eval₂Hom_X', ite_true, map_mul, MvPolynomial.eval₂Hom_C,
        RingHom.id_apply]
      rw [← mul_assoc, ← MvPolynomial.C_mul, hc, map_one, one_mul]

def projectiveLineUnitGradedScale (r : Rˣ) :
    projectiveLineGrading R →+*ᵍ projectiveLineGrading R where
  toRingHom := projectiveLineUnitPolynomialScale R r
  map_mem := by
    intro n p hp
    change p.IsHomogeneous n at hp
    change (projectiveLineUnitPolynomialScale R r p).IsHomogeneous n
    have h := hp.eval₂ MvPolynomial.C
      (fun b => if b = true then MvPolynomial.C (r : R) * MvPolynomial.X b
        else MvPolynomial.X b)
      (fun c => MvPolynomial.isHomogeneous_C Bool c)
      (fun b => by
        cases b
        · exact MvPolynomial.isHomogeneous_X R false
        · exact (MvPolynomial.isHomogeneous_X R true).C_mul (r : R))
    simpa only [one_mul, projectiveLineUnitPolynomialScale,
      MvPolynomial.coe_eval₂Hom] using h

theorem projectiveLineUnitGradedScale_inv_comp (r : Rˣ) :
    (projectiveLineUnitGradedScale R r).comp (projectiveLineUnitGradedScale R r⁻¹) =
      GradedRingHom.id (projectiveLineGrading R) := by
  apply GradedRingHom.ext
  intro p
  exact RingHom.congr_fun (projectiveLineUnitPolynomialScale_inv_comp R r) p

private theorem projectiveIrrelevant_map_le
    (f : projectiveLineGrading R →+*ᵍ projectiveLineGrading R) :
    (HomogeneousIdeal.irrelevant (projectiveLineGrading R)).map f ≤
      HomogeneousIdeal.irrelevant (projectiveLineGrading R) := by
  apply (HomogeneousIdeal.map_le_iff_le_comap f).mpr
  apply (HomogeneousIdeal.irrelevant_le (projectiveLineGrading R)).mpr
  intro n hn p hp
  exact HomogeneousIdeal.mem_irrelevant_of_mem (projectiveLineGrading R) hn (f.map_mem hp)

theorem projectiveLineUnitGradedScale_irrelevant_le (r : Rˣ) :
    HomogeneousIdeal.irrelevant (projectiveLineGrading R) ≤
      (HomogeneousIdeal.irrelevant (projectiveLineGrading R)).map
        (projectiveLineUnitGradedScale R r) := by
  have hi := projectiveLineUnitGradedScale_inv_comp R r
  calc
    HomogeneousIdeal.irrelevant (projectiveLineGrading R) =
        ((HomogeneousIdeal.irrelevant (projectiveLineGrading R)).map
          (projectiveLineUnitGradedScale R r⁻¹)).map (projectiveLineUnitGradedScale R r) := by
      rw [HomogeneousIdeal.map_map, hi, HomogeneousIdeal.map_id]
    _ ≤ _ := HomogeneousIdeal.map_mono _ (projectiveIrrelevant_map_le R _)

def projectiveLineUnitScaleHom (r : Rˣ) : projectiveLine R ⟶ projectiveLine R :=
  Proj.map (projectiveLineUnitGradedScale R r)
    (projectiveLineUnitGradedScale_irrelevant_le R r)

theorem projectiveLineUnitScaleHom_inv_comp (r : Rˣ) :
    projectiveLineUnitScaleHom R r ≫ projectiveLineUnitScaleHom R r⁻¹ =
      𝟙 (projectiveLine R) := by
  rw [projectiveLineUnitScaleHom, projectiveLineUnitScaleHom, ← Proj.map_comp]
  simp only [projectiveLineUnitGradedScale_inv_comp]
  exact Proj.map_id

def projectiveLineUnitScaleIso (r : Rˣ) : projectiveLine R ≅ projectiveLine R where
  hom := projectiveLineUnitScaleHom R r
  inv := projectiveLineUnitScaleHom R r⁻¹
  hom_inv_id := projectiveLineUnitScaleHom_inv_comp R r
  inv_hom_id := by simpa only [inv_inv] using projectiveLineUnitScaleHom_inv_comp R r⁻¹

end Ladic
