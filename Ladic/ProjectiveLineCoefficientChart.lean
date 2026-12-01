/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveLineCoefficientMap
public import Ladic.AffineLineCompactification

/-! The projective coefficient morphism restricts to the polynomial
coefficient map on the original affine-line chart. Casts are explicitly
transported across the fixed-coordinate equation. This retains the
original chart maps. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry HomogeneousLocalization Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R S : Type} [CommRing R] [CommRing S]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem projectiveLineCoefficientGradedMap_false (φ : R →+* S) :
    projectiveLineCoefficientGradedMap φ (MvPolynomial.X false) =
      MvPolynomial.X false := MvPolynomial.map_X φ false

def projectiveLineChartCoefficientMap (φ : R →+* S) :
    ProjectiveLineChartRing R →+* ProjectiveLineChartRing S :=
  (RingEquiv.cast
    (R := fun s : MvPolynomial Bool S => Away (projectiveLineGrading S) s)
    (projectiveLineCoefficientGradedMap_false φ)).toRingHom.comp
      (Away.map (projectiveLineCoefficientGradedMap φ) (MvPolynomial.X false))

private theorem coefficientAwayCast_mk {a b : MvPolynomial Bool S} (h : a = b)
    (ha : a ∈ projectiveLineGrading S 1) (hb : b ∈ projectiveLineGrading S 1)
    (n : ℕ) (p : MvPolynomial Bool S) (hp : p ∈ projectiveLineGrading S (n • 1)) :
    RingEquiv.cast
      (R := fun s : MvPolynomial Bool S => Away (projectiveLineGrading S) s) h
      (Away.mk (projectiveLineGrading S) ha n p hp) =
        Away.mk (projectiveLineGrading S) hb n p hp := by
  cases h
  rfl

private theorem coefficientSpecAwayCast_awayι {a b : MvPolynomial Bool S} (h : a = b)
    (ha : a ∈ projectiveLineGrading S 1) (hb : b ∈ projectiveLineGrading S 1) :
    Spec.map (CommRingCat.ofHom
      (RingEquiv.cast
        (R := fun s : MvPolynomial Bool S => Away (projectiveLineGrading S) s)
        h).toRingHom) ≫ Proj.awayι (projectiveLineGrading S) a ha (by decide : 0 < 1) =
      Proj.awayι (projectiveLineGrading S) b hb (by decide : 0 < 1) := by
  cases h
  change Spec.map (𝟙 (CommRingCat.of (Away (projectiveLineGrading S) a))) ≫ _ = _
  simp

theorem projectiveLineChartCoefficientMap_mk (φ : R →+* S) (n : ℕ)
    (p : MvPolynomial Bool R) (hp : p ∈ projectiveLineGrading R (n • 1)) :
    projectiveLineChartCoefficientMap φ
        (Away.mk _ (MvPolynomial.isHomogeneous_X R false) n p hp) =
      Away.mk _ (MvPolynomial.isHomogeneous_X S false) n
        (MvPolynomial.map φ p) ((projectiveLineCoefficientGradedMap φ).map_mem hp) := by
  change RingEquiv.cast
      (R := fun s : MvPolynomial Bool S => Away (projectiveLineGrading S) s)
      (projectiveLineCoefficientGradedMap_false φ)
      (Away.map (projectiveLineCoefficientGradedMap φ) (MvPolynomial.X false)
        (Away.mk _ (MvPolynomial.isHomogeneous_X R false) n p hp)) = _
  rw [Away.map_mk]
  exact coefficientAwayCast_mk (projectiveLineCoefficientGradedMap_false φ)
    ((projectiveLineCoefficientGradedMap φ).map_mem (MvPolynomial.isHomogeneous_X R false))
    (MvPolynomial.isHomogeneous_X S false) n
    (MvPolynomial.map φ p) ((projectiveLineCoefficientGradedMap φ).map_mem hp)

private theorem dehomogenize_coefficient_map (φ : R →+* S) :
    (projectiveLineDehomogenize S).comp (MvPolynomial.map φ) =
      (Polynomial.mapRingHom φ).comp (projectiveLineDehomogenize R) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [projectiveLineDehomogenize]
  · intro b
    cases b <;> simp [projectiveLineDehomogenize]

theorem projectiveLineChartCoefficientMap_toPolynomial (φ : R →+* S) :
    (projectiveLineChartToPolynomial S).comp (projectiveLineChartCoefficientMap φ) =
      (Polynomial.mapRingHom φ).comp (projectiveLineChartToPolynomial R) := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (projectiveLineGrading R)
    (MvPolynomial.isHomogeneous_X R false) z
  simp only [RingHom.comp_apply, projectiveLineChartCoefficientMap_mk,
    projectiveLineChartToPolynomial_mk]
  exact RingHom.congr_fun (dehomogenize_coefficient_map φ) p

private theorem projectiveLineCoefficient_fixedAway (φ : R →+* S) :
    Proj.awayι (projectiveLineGrading S) (MvPolynomial.X false)
        (MvPolynomial.isHomogeneous_X S false) (by decide : 0 < 1) ≫
      projectiveLineCoefficientMorphism φ =
    Spec.map (CommRingCat.ofHom (projectiveLineChartCoefficientMap φ)) ≫
      Proj.awayι (projectiveLineGrading R) (MvPolynomial.X false)
        (MvPolynomial.isHomogeneous_X R false) (by decide : 0 < 1) := by
  let f := projectiveLineCoefficientGradedMap φ
  have h := Proj.awayι_comp_map f (projectiveLineCoefficientGradedMap_admissible φ)
    (by decide : 0 < 1) (MvPolynomial.X false) (MvPolynomial.isHomogeneous_X R false)
  have hc := coefficientSpecAwayCast_awayι (projectiveLineCoefficientGradedMap_false φ)
    (f.map_mem (MvPolynomial.isHomogeneous_X R false)) (MvPolynomial.isHomogeneous_X S false)
  unfold projectiveLineCoefficientMorphism
  conv_lhs => rw [← hc]
  rw [Category.assoc, h, ← Category.assoc, ← Spec.map_comp]
  rfl

theorem affineLineProjectiveInclusion_coefficientMap (φ : R →+* S) :
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)) ≫
        affineLineProjectiveInclusion R =
      affineLineProjectiveInclusion S ≫ projectiveLineCoefficientMorphism φ := by
  unfold affineLineProjectiveInclusion
  change Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)) ≫
      (Spec.map (CommRingCat.ofHom (projectiveLineChartEquiv R).symm.toRingHom) ≫ _) =
    (Spec.map (CommRingCat.ofHom (projectiveLineChartEquiv S).symm.toRingHom) ≫ _) ≫
      projectiveLineCoefficientMorphism φ
  rw [Category.assoc, projectiveLineCoefficient_fixedAway,
    ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun f => Spec.map f ≫ Proj.awayι (projectiveLineGrading R)
    (MvPolynomial.X false) (MvPolynomial.isHomogeneous_X R false) (by decide))
  apply CommRingCat.hom_ext
  exact (projectiveLineChartCoefficientMap_toPolynomial φ).symm

end Ladic
