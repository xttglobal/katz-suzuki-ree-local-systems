/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOpenChartFunctionFieldFractionEquiv

/-! Pulling the original affine chart coefficient to a further specified
affine scheme preserves the ring homomorphism. This is the
structural-ring comparison used for the same section on an overlap. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R T : Type} [CommRing R] [CommRing T] {X : Scheme}
variable (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
variable (f : R →+* T)

theorem nativeAffineChartComposite_preimageTop :
    (⊤ : (Spec (CommRingCat.of T)).Opens) ≤
      (Spec.map (CommRingCat.ofHom f) ≫ j) ⁻¹ᵁ
        (j ''ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) := by
  intro t _
  exact ⟨Spec.map (CommRingCat.ofHom f) t, trivial, rfl⟩

theorem nativeAffineChartComposite_ringCoordinate (r : R) :
    (Scheme.ΓSpecIso (CommRingCat.of T)).hom
      (((Spec.map (CommRingCat.ofHom f) ≫ j).appLE
          (j ''ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) ⊤
          (nativeAffineChartComposite_preimageTop j f))
        (nativeOpenChartRingEquiv j r)) = f r := by
  let U := j ''ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)
  let k := Spec.map (CommRingCat.ofHom f)
  have hk : k.appLE ⊤ ⊤ le_top = k.appTop := k.appLE_eq_app
  have hc : (j.appIso ⊤).hom ≫ k.appTop =
      (k ≫ j).appLE U ⊤ (nativeAffineChartComposite_preimageTop j f) := by
    have h := Scheme.Hom.appLE_comp_appLE k j U ⊤ ⊤
      (j.preimage_image_eq ⊤).ge le_top
    rw [← j.appIso_hom', hk] at h
    exact h
  let s : Γ(X, U) := nativeOpenChartRingEquiv j r
  have he : (j.appIso ⊤).hom s = (Scheme.ΓSpecIso (CommRingCat.of R)).inv r := by
    change (j.appIso ⊤).hom
      ((j.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) = _
    exact Iso.inv_hom_id_apply _ _
  have hv : (k ≫ j).appLE U ⊤ (nativeAffineChartComposite_preimageTop j f) s =
      k.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) :=
    (congrArg (fun m : Γ(X, U) ⟶ Γ(Spec (CommRingCat.of T), ⊤) => m s) hc).symm.trans
      (congrArg k.appTop he)
  have hn : (Scheme.ΓSpecIso (CommRingCat.of T)).hom
      (k.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) = f r := by
    have h := congrArg
      (fun m : Γ(Spec (CommRingCat.of R), ⊤) ⟶ CommRingCat.of T =>
        m ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r))
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f))
    have hcancel : (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom'
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) = r := by
      have hi := congrArg
        (fun m : CommRingCat.of R ⟶ CommRingCat.of R => m.hom' r)
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv_hom_id
      exact hi
    exact h.trans (congrArg f hcancel)
  exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of T)).hom hv).trans hn

end Ladic
