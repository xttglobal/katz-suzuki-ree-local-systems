/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveLineUnitScaling

/-! The constructed projective automorphism preserves the map to Spec R.
This compatibility is proved on the homogeneous affine cover; it is not
an assumption about a compactification. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (R : Type) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem projectiveLineUnitPolynomialScale_constant (r : Rˣ) (c : R) :
    projectiveLineUnitPolynomialScale R r (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem projectiveLineScale_away_constant (r : Rˣ)
    (s : MvPolynomial Bool R) (c : R) :
    Away.map (projectiveLineUnitGradedScale R r) s
        (fromZeroRingHom (projectiveLineGrading R) _ (projectiveLineConstant R c)) =
      fromZeroRingHom (projectiveLineGrading R) _ (projectiveLineConstant R c) := by
  change HomogeneousLocalization.map (projectiveLineUnitGradedScale R r) _
      (HomogeneousLocalization.mk ⟨0, projectiveLineConstant R c, 1, _⟩) =
    HomogeneousLocalization.mk ⟨0, projectiveLineConstant R c, 1, _⟩
  rw [HomogeneousLocalization.map_mk]
  congr 1
  apply HomogeneousLocalization.NumDenSameDeg.ext
  · rfl
  · exact projectiveLineUnitPolynomialScale_constant R r c
  · exact map_one _

private theorem specThreeMapsSquare
    {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (a : A →+* B) (b : B →+* C) (c : C →+* D) (d : B →+* D)
    (h : c.comp (b.comp a) = d.comp a) :
    Spec.map (CommRingCat.ofHom c) ≫
        (Spec.map (CommRingCat.ofHom b) ≫ Spec.map (CommRingCat.ofHom a)) =
      Spec.map (CommRingCat.ofHom d) ≫ Spec.map (CommRingCat.ofHom a) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun k : A →+* D => Spec.map (CommRingCat.ofHom k)) h

private theorem projectiveLineScale_away_constant_square (r : Rˣ)
    (s : MvPolynomial Bool R) :
    (Away.map (projectiveLineUnitGradedScale R r) s).comp
        ((fromZeroRingHom (projectiveLineGrading R) (Submonoid.powers s)).comp
          (projectiveLineConstantEquiv R).toRingHom) =
      (fromZeroRingHom (projectiveLineGrading R)
        (Submonoid.powers (projectiveLineUnitGradedScale R r s))).comp
          (projectiveLineConstantEquiv R).toRingHom := by
  apply RingHom.ext
  intro c
  exact projectiveLineScale_away_constant R r s c

private theorem projectiveLineScale_away_over (r : Rˣ) (i : ℕ)
    (hi : 0 < i) (s : MvPolynomial Bool R)
    (hs : s ∈ projectiveLineGrading R i) :
    Proj.awayι (projectiveLineGrading R) (projectiveLineUnitGradedScale R r s)
        ((projectiveLineUnitGradedScale R r).map_mem hs) hi ≫
      (projectiveLineUnitScaleHom R r ≫ projectiveLineStructureMap R) =
    Proj.awayι (projectiveLineGrading R) (projectiveLineUnitGradedScale R r s)
        ((projectiveLineUnitGradedScale R r).map_mem hs) hi ≫
      projectiveLineStructureMap R := by
  let f := projectiveLineUnitGradedScale R r
  let hf := projectiveLineUnitGradedScale_irrelevant_le R r
  change Proj.awayι (projectiveLineGrading R) (f s) (f.map_mem hs) hi ≫
      (Proj.map f hf ≫ projectiveLineStructureMap R) =
    Proj.awayι (projectiveLineGrading R) (f s) (f.map_mem hs) hi ≫
      projectiveLineStructureMap R
  rw [← Category.assoc, Proj.awayι_comp_map f hf hi s hs]
  unfold projectiveLineStructureMap
  simp only [Category.assoc]
  rw [Proj.awayι_toSpecZero_assoc (projectiveLineGrading R) s hs hi,
    Proj.awayι_toSpecZero_assoc (projectiveLineGrading R) (f s) (f.map_mem hs) hi]
  exact specThreeMapsSquare (projectiveLineConstantEquiv R).toRingHom
    (fromZeroRingHom (projectiveLineGrading R) (Submonoid.powers s))
    (Away.map f s)
    (fromZeroRingHom (projectiveLineGrading R) (Submonoid.powers (f s)))
    (projectiveLineScale_away_constant_square R r s)

theorem projectiveLineUnitScaleHom_over (r : Rˣ) :
    projectiveLineUnitScaleHom R r ≫ projectiveLineStructureMap R =
      projectiveLineStructureMap R := by
  let f := projectiveLineUnitGradedScale R r
  let hf := projectiveLineUnitGradedScale_irrelevant_le R r
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun s => ?_
  let a : (i : ℕ+) × ↥(projectiveLineGrading R i) := s
  change Proj.awayι (projectiveLineGrading R) (f a.2)
      (f.map_mem a.2.2) a.1.2 ≫
        (projectiveLineUnitScaleHom R r ≫ projectiveLineStructureMap R) =
    Proj.awayι (projectiveLineGrading R) (f a.2)
      (f.map_mem a.2.2) a.1.2 ≫ projectiveLineStructureMap R
  exact projectiveLineScale_away_over R r a.1 a.1.2 a.2 a.2.2

end Ladic
