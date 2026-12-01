/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveLineUnitScalingStructure
public import Ladic.AffineLineCompactification

/-! The diagonal projective automorphism restricts to the affine chart
by x -> r*x, with the original chart inclusion retained. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry HomogeneousLocalization Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (R : Type) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem projectiveLineUnitGradedScale_false (r : Rˣ) :
    projectiveLineUnitGradedScale R r (MvPolynomial.X false) = MvPolynomial.X false := by
  change projectiveLineUnitPolynomialScale R r (MvPolynomial.X false) = _
  simp [projectiveLineUnitPolynomialScale]

def projectiveLineChartUnitScale (r : Rˣ) :
    ProjectiveLineChartRing R →+* ProjectiveLineChartRing R :=
  (RingEquiv.cast (R := fun s : MvPolynomial Bool R => Away (projectiveLineGrading R) s)
    (projectiveLineUnitGradedScale_false R r)).toRingHom.comp
      (Away.map (projectiveLineUnitGradedScale R r) (MvPolynomial.X false))

private theorem awayCast_mk {a b : MvPolynomial Bool R} (h : a = b)
    (ha : a ∈ projectiveLineGrading R 1) (hb : b ∈ projectiveLineGrading R 1)
    (n : ℕ) (p : MvPolynomial Bool R) (hp : p ∈ projectiveLineGrading R (n • 1)) :
    RingEquiv.cast (R := fun s : MvPolynomial Bool R => Away (projectiveLineGrading R) s) h
      (Away.mk (projectiveLineGrading R) ha n p hp) =
        Away.mk (projectiveLineGrading R) hb n p hp := by
  cases h
  rfl

private theorem specAwayCast_awayι {a b : MvPolynomial Bool R} (h : a = b)
    (ha : a ∈ projectiveLineGrading R 1) (hb : b ∈ projectiveLineGrading R 1) :
    Spec.map (CommRingCat.ofHom
      (RingEquiv.cast (R := fun s : MvPolynomial Bool R => Away (projectiveLineGrading R) s)
        h).toRingHom) ≫ Proj.awayι (projectiveLineGrading R) a ha (by decide : 0 < 1) =
      Proj.awayι (projectiveLineGrading R) b hb (by decide : 0 < 1) := by
  cases h
  change Spec.map (𝟙 (CommRingCat.of (Away (projectiveLineGrading R) a))) ≫ _ = _
  simp

theorem projectiveLineChartUnitScale_mk (r : Rˣ) (n : ℕ)
    (p : MvPolynomial Bool R) (hp : p ∈ projectiveLineGrading R (n • 1)) :
    projectiveLineChartUnitScale R r
        (Away.mk _ (MvPolynomial.isHomogeneous_X R false) n p hp) =
      Away.mk _ (MvPolynomial.isHomogeneous_X R false) n
        (projectiveLineUnitPolynomialScale R r p)
        ((projectiveLineUnitGradedScale R r).map_mem hp) := by
  change RingEquiv.cast
      (R := fun s : MvPolynomial Bool R => Away (projectiveLineGrading R) s)
      (projectiveLineUnitGradedScale_false R r)
      (Away.map (projectiveLineUnitGradedScale R r) (MvPolynomial.X false)
        (Away.mk _ (MvPolynomial.isHomogeneous_X R false) n p hp)) = _
  rw [Away.map_mk]
  exact awayCast_mk R (projectiveLineUnitGradedScale_false R r)
    ((projectiveLineUnitGradedScale R r).map_mem (MvPolynomial.isHomogeneous_X R false))
    (MvPolynomial.isHomogeneous_X R false) n
    (projectiveLineUnitPolynomialScale R r p) ((projectiveLineUnitGradedScale R r).map_mem hp)

def affineLineUnitPolynomialScale (r : Rˣ) : R[X] →+* R[X] :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (r : R) * Polynomial.X)

private theorem dehomogenize_unit_scale (r : Rˣ) :
    (projectiveLineDehomogenize R).comp (projectiveLineUnitPolynomialScale R r) =
      (affineLineUnitPolynomialScale R r).comp (projectiveLineDehomogenize R) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [projectiveLineDehomogenize, projectiveLineUnitPolynomialScale,
      affineLineUnitPolynomialScale]
  · intro b
    cases b <;> simp [projectiveLineDehomogenize,
      projectiveLineUnitPolynomialScale, affineLineUnitPolynomialScale]

theorem projectiveLineChartUnitScale_toPolynomial (r : Rˣ) :
    (projectiveLineChartToPolynomial R).comp (projectiveLineChartUnitScale R r) =
      (affineLineUnitPolynomialScale R r).comp (projectiveLineChartToPolynomial R) := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (projectiveLineGrading R)
    (MvPolynomial.isHomogeneous_X R false) z
  simp only [RingHom.comp_apply, projectiveLineChartUnitScale_mk,
    projectiveLineChartToPolynomial_mk]
  exact RingHom.congr_fun (dehomogenize_unit_scale R r) p

private theorem projectiveLineScale_fixedAway (r : Rˣ) :
    Proj.awayι (projectiveLineGrading R) (MvPolynomial.X false)
        (MvPolynomial.isHomogeneous_X R false) (by decide : 0 < 1) ≫
      projectiveLineUnitScaleHom R r =
    Spec.map (CommRingCat.ofHom (projectiveLineChartUnitScale R r)) ≫
      Proj.awayι (projectiveLineGrading R) (MvPolynomial.X false)
        (MvPolynomial.isHomogeneous_X R false) (by decide : 0 < 1) := by
  let f := projectiveLineUnitGradedScale R r
  have h := Proj.awayι_comp_map (projectiveLineUnitGradedScale R r)
    (projectiveLineUnitGradedScale_irrelevant_le R r) (by decide : 0 < 1)
    (MvPolynomial.X false) (MvPolynomial.isHomogeneous_X R false)
  have hc := specAwayCast_awayι R (projectiveLineUnitGradedScale_false R r)
    (f.map_mem (MvPolynomial.isHomogeneous_X R false)) (MvPolynomial.isHomogeneous_X R false)
  unfold projectiveLineUnitScaleHom
  conv_lhs => rw [← hc]
  rw [Category.assoc, h, ← Category.assoc, ← Spec.map_comp]
  rfl

theorem affineLineProjectiveInclusion_unitScale (r : Rˣ) :
    Spec.map (CommRingCat.ofHom (affineLineUnitPolynomialScale R r)) ≫
        affineLineProjectiveInclusion R =
      affineLineProjectiveInclusion R ≫ projectiveLineUnitScaleHom R r := by
  unfold affineLineProjectiveInclusion
  change Spec.map (CommRingCat.ofHom (affineLineUnitPolynomialScale R r)) ≫
      (Spec.map (CommRingCat.ofHom (projectiveLineChartEquiv R).symm.toRingHom) ≫ _) =
    (Spec.map (CommRingCat.ofHom (projectiveLineChartEquiv R).symm.toRingHom) ≫ _) ≫
      projectiveLineUnitScaleHom R r
  rw [Category.assoc, projectiveLineScale_fixedAway R r,
    ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
    ← Spec.map_comp]
  apply congrArg (fun f => Spec.map f ≫ Proj.awayι (projectiveLineGrading R)
    (MvPolynomial.X false) (MvPolynomial.isHomogeneous_X R false) (by decide))
  apply CommRingCat.hom_ext
  exact (projectiveLineChartUnitScale_toPolynomial R r).symm

end Ladic
