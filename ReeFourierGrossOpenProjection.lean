/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierProductLaurentCubicCover
public import Ree.OriginalLocalFourierProperOverlapQuotientRings
public import Ree.OriginalLocalFourierProductProperCommonOpenNativeSign

/-! The product-cover identification preserves the Laurent W-map. This
replay only uses the chart algebras and the product-cover isomorphism.
Source: `Ree.OriginalLocalFourierProductProperCommonOpenProjection`. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial Ladic CategoryTheory Limits AlgebraicGeometry
open scoped LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem fourierGrossProductCommonOpen_projection
    (n : ℕ) (s : Kˣ) :
    (originalLocalFourierProductProperCommonOpenIso n s).hom ≫
      Spec.map (CommRingCat.ofHom (InfinityChart.originalFourierProperOverlapQuotientRingHom n s)) =
    (originalLocalFourierProductCover n s).hom := by
  let a := originalLocalFourierProductLaurentCubicIso n s
  let b := InfinityChart.originalFourierLaurentCubicOpenIso n (s : K)
  let q := Spec.map (CommRingCat.ofHom (InfinityChart.originalFourierLaurentCubicSourceQuotientRingHom n s))
  let r := Spec.map (CommRingCat.ofHom (InfinityChart.originalFourierProperOverlapQuotientRingHom n s))
  have hb : b.hom ≫ r = q := by
    have h := originalFourierProperOverlapQuotientSpec_projection n s
    calc
      _ = b.hom ≫ (b.inv ≫ q) := congrArg (fun f => b.hom ≫ f) h.symm
      _ = _ := Iso.hom_inv_id_assoc b q
  have ha : a.inv ≫ q = (originalLocalFourierProductCover n s).hom := by
    calc
      _ = a.inv ≫ (a.hom ≫ (originalLocalFourierProductCover n s).hom) :=
        congrArg (fun f => a.inv ≫ f)
          (originalLocalFourierProductLaurentCubicIso_projection n s).symm
      _ = _ := Iso.inv_hom_id_assoc a _
  change (a.inv ≫ b.hom) ≫ r = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f => a.inv ≫ f) hb).trans ha)

end Ree
