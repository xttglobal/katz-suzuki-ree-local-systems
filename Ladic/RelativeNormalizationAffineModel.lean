/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.IntegralClosureCoordinateEquivalence
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.Algebra.Category.Ring.Instances

/-! The canonical top affine chart identifies relative normalization over
an affine base with its integral closure. Its dense source map is the
field embedding after the Gamma-Spec coordinates are removed. This is
independent of any common-overlap gluing factory. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

private def affineNormalizationChartIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [IsAffine Y] :
    letI := f.appTop.hom.toAlgebra
    Spec (.of (integralClosure Γ(Y, ⊤) Γ(X, ⊤))) ≅ f.normalization := by
  let U : Y.affineOpens := ⟨⊤, isAffineOpen_top Y⟩
  let m := f.normalizationOpenCover.f U
  have hr : m.opensRange = ⊤ := by
    exact (f.fromNormalization_preimage U).symm.trans f.fromNormalization.preimage_top
  letI : Surjective m := ⟨by
    intro x
    have hx : x ∈ m.opensRange := by rw [hr]; trivial
    exact hx⟩
  letI : IsIso m := (isIso_iff_isOpenImmersion_and_surjective m).mpr
    ⟨inferInstance, inferInstance⟩
  exact @asIso _ _ _ _ m ‹IsIso m›

def relativeNormalizationAffineModel {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [IsAffine Y] :
    letI := f.appTop.hom.toAlgebra
    f.normalization ≅ Spec (.of (integralClosure Γ(Y, ⊤) Γ(X, ⊤))) :=
  (affineNormalizationChartIso f).symm

theorem relativeNormalizationAffineModel_generic {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [IsAffine Y] :
    letI := f.appTop.hom.toAlgebra
    f.toNormalization ≫ (relativeNormalizationAffineModel f).hom =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (integralClosure Γ(Y, ⊤) Γ(X, ⊤)).val.toRingHom) := by
  let U : Y.affineOpens := ⟨⊤, isAffineOpen_top Y⟩
  let m := f.normalizationOpenCover.f U
  letI := f.appTop.hom.toAlgebra
  have h := f.ι_toNormalization U
  change (⊤ : X.Opens).ι ≫ f.toNormalization = (⊤ : X.Opens).toSpecΓ ≫ _ ≫ m at h
  rw [Scheme.Opens.toSpecΓ_top] at h
  have h₀ : f.toNormalization = (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (integralClosure Γ(Y, ⊤) Γ(X, ⊤)).val.toRingHom)) ≫ m := by
    apply (cancel_epi X.topIso.hom).mp
    simpa only [Scheme.topIso_hom, Category.assoc, U] using! h
  change f.toNormalization ≫ (affineNormalizationChartIso f).inv = _
  rw [h₀]
  change (_ ≫ (affineNormalizationChartIso f).hom) ≫ (affineNormalizationChartIso f).inv = _
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private def specNormalizationCoordinateEquiv {R A : Type u} [CommRing R] [CommRing A]
    (φ : R →+* A) :
    letI := φ.toAlgebra
    letI := (Spec.map (CommRingCat.ofHom φ)).appTop.hom.toAlgebra
    integralClosure R A ≃+*
      integralClosure Γ(Spec (.of R), ⊤) Γ(Spec (.of A), ⊤) := by
  letI := φ.toAlgebra
  let f := Spec.map (CommRingCat.ofHom φ)
  letI := f.appTop.hom.toAlgebra
  let eR : R ≃+* Γ(Spec (.of R), ⊤) :=
    (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  let eA : A ≃+* Γ(Spec (.of A), ⊤) :=
    (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv
  have h : (algebraMap Γ(Spec (.of R), ⊤) Γ(Spec (.of A), ⊤)).comp eR.toRingHom =
      eA.toRingHom.comp (algebraMap R A) :=
    congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm
  exact integralClosureCoordinateEquiv eR eA h

def specRelativeNormalizationModel {R A : Type u} [CommRing R] [CommRing A]
    (φ : R →+* A) :
    letI := φ.toAlgebra
    (Spec.map (CommRingCat.ofHom φ)).normalization ≅ Spec (.of (integralClosure R A)) :=
  relativeNormalizationAffineModel (Spec.map (CommRingCat.ofHom φ)) ≪≫
    Scheme.Spec.mapIso (specNormalizationCoordinateEquiv φ).toCommRingCatIso.op

theorem specRelativeNormalizationModel_generic {R A : Type u} [CommRing R] [CommRing A]
    (φ : R →+* A) :
    letI := φ.toAlgebra
    (Spec.map (CommRingCat.ofHom φ)).toNormalization ≫ (specRelativeNormalizationModel φ).hom =
      Spec.map (CommRingCat.ofHom (integralClosure R A).val.toRingHom) := by
  letI := φ.toAlgebra
  let f := Spec.map (CommRingCat.ofHom φ)
  letI := f.appTop.hom.toAlgebra
  let e := specNormalizationCoordinateEquiv φ
  have he : CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom
      (integralClosure Γ(Spec (.of R), ⊤) Γ(Spec (.of A), ⊤)).val.toRingHom ≫
        (Scheme.ΓSpecIso (.of A)).hom = CommRingCat.ofHom (integralClosure R A).val.toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
      ((Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm x.val) = x.val
    exact RingEquiv.apply_symm_apply _ _
  change f.toNormalization ≫
    ((relativeNormalizationAffineModel f).hom ≫ Spec.map (CommRingCat.ofHom e.toRingHom)) = _
  rw [← Category.assoc, relativeNormalizationAffineModel_generic,
    ← SpecMap_ΓSpecIso_hom (.of A)]
  rw [← Spec.map_comp, ← Spec.map_comp, he]

end Ladic
