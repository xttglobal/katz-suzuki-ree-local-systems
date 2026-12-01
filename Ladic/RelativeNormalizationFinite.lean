/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Ladic.IntegralClosureCoordinateEquivalence
import Ladic.RelativeNormalizationFunctoriality

/-! Finiteness of relative normalization is a theorem about its affine
normalization diagrams. This criterion keeps the scheme normalization
object, rather than introducing a separately glued model. It is an
internal step for the finite equation-field compactification. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

theorem relativeNormalization_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]
    (hfinite : ∀ (U : Y.Opens), IsAffineOpen U →
      letI := (f.app U).hom.toAlgebra
      Module.Finite Γ(Y, U) (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U))) :
    IsFinite f.fromNormalization := by
  refine { finite_app := ?_ }
  intro U hU
  letI := (f.app U).hom.toAlgebra
  letI : Module.Finite Γ(Y, U) (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)) := hfinite U hU
  rw [f.fromNormalization_app hU]
  change ((f.normalizationObjIso hU).inv.hom.comp
    (algebraMap Γ(Y, U) (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)))).Finite
  exact (RingHom.Finite.of_surjective _
    (ConcreteCategory.bijective_of_isIso (f.normalizationObjIso hU).inv).2).comp
      (RingHom.finite_algebraMap.mpr inferInstance)

theorem relativeNormalization_affine_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [IsAffine Y]
    (hfinite : letI := f.appTop.hom.toAlgebra
      Module.Finite Γ(Y, ⊤) (integralClosure Γ(Y, ⊤) Γ(X, ⊤))) :
    IsFinite f.fromNormalization := by
  rw [HasAffineProperty.iff_of_isAffine (P := @IsFinite)]
  refine ⟨isAffine_of_isAffineHom f.fromNormalization, ?_⟩
  letI := f.appTop.hom.toAlgebra
  letI : Module.Finite Γ(Y, ⊤) (integralClosure Γ(Y, ⊤) Γ(X, ⊤)) := hfinite
  change (f.fromNormalization.app ⊤).hom.Finite
  rw [f.fromNormalization_app (isAffineOpen_top Y)]
  change ((f.normalizationObjIso (isAffineOpen_top Y)).inv.hom.comp
    (algebraMap Γ(Y, ⊤) (integralClosure Γ(Y, ⊤) Γ(X, ⊤)))).Finite
  exact (RingHom.Finite.of_surjective _
    (ConcreteCategory.bijective_of_isIso
      (f.normalizationObjIso (isAffineOpen_top Y)).inv).2).comp
        (RingHom.finite_algebraMap.mpr hfinite)

theorem specRelativeNormalization_isFinite {R A : Type u} [CommRing R] [CommRing A]
    (φ : R →+* A)
    (hfinite : letI := φ.toAlgebra; Module.Finite R (integralClosure R A)) :
    IsFinite (Spec.map (CommRingCat.ofHom φ)).fromNormalization := by
  apply relativeNormalization_affine_isFinite
  letI : Algebra R A := φ.toAlgebra
  letI : Module.Finite R (integralClosure R A) := hfinite
  let f := Spec.map (CommRingCat.ofHom φ)
  letI := f.appTop.hom.toAlgebra
  let eR : R ≃+* Γ(Spec (.of R), ⊤) :=
    (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  let eA : A ≃+* Γ(Spec (.of A), ⊤) :=
    (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv
  have h : (algebraMap Γ(Spec (.of R), ⊤) Γ(Spec (.of A), ⊤)).comp eR.toRingHom =
      eA.toRingHom.comp (algebraMap R A) := by
    exact congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm
  exact RingHom.finite_algebraMap.mp
    (integralClosureCoordinateEquiv_finite eR eA h)

theorem relativeNormalization_chartFinite {X Y U : Scheme.{u}}
    (f : X ⟶ Y) (f₀ : X ⟶ U) (j : U ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f₀] [QuasiSeparated f₀]
    [IsOpenImmersion j] (hf : f₀ ≫ j = f)
    (hfinite : IsFinite f₀.fromNormalization) :
    IsFinite (pullback.snd f.fromNormalization j) := by
  have hp : IsPullback (𝟙 X) f₀ f j :=
    IsPullback.of_horiz_isIso_mono ⟨by simpa using hf.symm⟩
  let e := hp.isoPullback
  let eN := relativeNormalizationSourceIso (pullback.snd f j) f₀ e.symm
    hp.isoPullback_inv_snd
  let m := eN.inv ≫ f.normalizationPullback j
  have hm : m ≫ pullback.snd f.fromNormalization j = f₀.fromNormalization := by
    dsimp only [m]
    rw [Category.assoc, f.normalizationPullback_snd]
    exact relativeNormalizationMap_projection f₀ (pullback.snd f j) e.hom
      hp.isoPullback_hom_snd
  letI : IsIso m := inferInstance
  rw [← hm, MorphismProperty.cancel_left_of_respectsIso @IsFinite] at hfinite
  exact hfinite

end Ladic
