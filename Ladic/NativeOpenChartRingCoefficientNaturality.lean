/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeAffineChartCompositeRingCoordinate

/-! The section-ring map carries a specified affine chart coefficient to
the coefficient of the specified target chart. The chart square is
retained, including its original ring homomorphism. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R T : Type} [CommRing R] [CommRing T] {X Y : Scheme}

theorem nativeOpenChartRingCoefficient_naturality
    (jR : Spec (CommRingCat.of R) ⟶ Y) [IsOpenImmersion jR]
    (jT : Spec (CommRingCat.of T) ⟶ X) [IsOpenImmersion jT]
    (f : X ⟶ Y) (α : R →+* T)
    (h : jT ≫ f = Spec.map (CommRingCat.ofHom α) ≫ jR)
    (hV : jT ''ᵁ (⊤ : (Spec (CommRingCat.of T)).Opens) ≤
      f ⁻¹ᵁ (jR ''ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens))) (r : R) :
    (f.appLE (jR ''ᵁ ⊤) (jT ''ᵁ ⊤) hV) (nativeOpenChartRingEquiv jR r) =
      nativeOpenChartRingEquiv jT (α r) := by
  let U := jR ''ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)
  let V := jT ''ᵁ (⊤ : (Spec (CommRingCat.of T)).Opens)
  have hc : f.appLE U V hV ≫ (jT.appIso ⊤).hom =
      (Spec.map (CommRingCat.ofHom α) ≫ jR).appLE U ⊤
        (nativeAffineChartComposite_preimageTop jR α) := by
    have hh := Scheme.Hom.appLE_comp_appLE jT f U V ⊤ hV
      (jT.preimage_image_eq ⊤).ge
    rw [← jT.appIso_hom'] at hh
    simpa only [h] using hh
  have hv := congrArg
    (fun m : Γ(Y, U) ⟶ Γ(Spec (CommRingCat.of T), ⊤) =>
      m (nativeOpenChartRingEquiv jR r)) hc
  have he : (nativeOpenChartRingEquiv jT).symm
      ((f.appLE U V hV) (nativeOpenChartRingEquiv jR r)) = α r := by
    change (Scheme.ΓSpecIso (CommRingCat.of T)).hom
      ((jT.appIso ⊤).hom ((f.appLE U V hV) (nativeOpenChartRingEquiv jR r))) = α r
    exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of T)).hom hv).trans
      (nativeAffineChartComposite_ringCoordinate jR α r)
  exact (nativeOpenChartRingEquiv jT).symm.injective
    (he.trans ((nativeOpenChartRingEquiv jT).symm_apply_apply (α r)).symm)

end Ladic
