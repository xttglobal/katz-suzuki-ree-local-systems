/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeSchemeOpenChartUnitNormPresheaf

/-! On every original ambient subopen contained in a Cartesian open
chart, the mixed chart structural-unit coefficient is an isomorphism.
Open-image pullback geometry gives source range; the open-immersion app
and inverse-open equality supply ISO. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X Y A B : Scheme.{u}}

theorem nativeCartesianChart_preimage_le_sourceRange
    (p : X ⟶ Y) (q : A ⟶ B) (b : A ⟶ X) (i : B ⟶ Y)
    [IsOpenImmersion b] [IsOpenImmersion i]
    (H : IsPullback q b i p) (W : Y.Opens) (hW : W ≤ i.opensRange) :
    p ⁻¹ᵁ W ≤ b.opensRange := by
  have hi : i ''ᵁ (i ⁻¹ᵁ W)=W :=
    (i.image_preimage_eq_opensRange_inf W).trans (inf_eq_right.mpr hW)
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H (i ⁻¹ᵁ W)
  have e : b ''ᵁ (q ⁻¹ᵁ (i ⁻¹ᵁ W))=p ⁻¹ᵁ W :=
    h.trans (congrArg (fun V => p ⁻¹ᵁ V) hi)
  exact e ▸ b.image_le_opensRange (q ⁻¹ᵁ (i ⁻¹ᵁ W))

theorem nativeCartesianChartUnitCoefficient_isIso
    (p : X ⟶ Y) (q : A ⟶ B) (b : A ⟶ X) (i : B ⟶ Y)
    [IsOpenImmersion b] [IsOpenImmersion i]
    (H : IsPullback q b i p) (W : Y.Opens) (hW : W ≤ i.opensRange) :
    IsIso ((nativeSchemeCommutingSquareUnitPushforward p q b i H.w.symm).hom.app (op W)) := by
  let S := p ⁻¹ᵁ W
  let T := q ⁻¹ᵁ i ⁻¹ᵁ W
  have e : b ⁻¹ᵁ S=T := nativeSchemeOpenChart_preimage p q b i H.w.symm W
  letI : IsIso (b.app S) := b.isIso_app S
    (nativeCartesianChart_preimage_le_sourceRange p q b i H W hW)
  change IsIso (ringUnitsAdditiveFunctor.map
    (b.app S ≫ A.presheaf.map (eqToHom e.symm).op))
  infer_instance

end Ladic
