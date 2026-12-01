/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.LargeCharacterSectionProduct

/-! The fixed-section product is bilinear over the coefficient sections
on the base site object. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {U : X.ProEt} {G : Type w} [Group G] [Finite G]
  {K : Type v} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  (a : G →* Aut U) (χ ψ : G →* Kˣ) (V : X.ProEt)

local instance largeCharacterSectionCoefficientCommRing :
    CommRing ((coefficientRing X K).obj.obj (op V)) :=
  inferInstanceAs (CommRing C(V.left, K))

theorem largeCharacterSection_smul
    (r : (coefficientRing X K).obj.obj (op V))
    (s : (characterSheaf a χ).val.obj (op V)) :
    characterSection a χ V (r • s) =
      (show C(V.left, K) from r).comp
          (prod.snd : U ⨯ V ⟶ V).left.base.hom * characterSection a χ V s :=
  ((characterSheafι a χ).val.app (op V)).hom.map_smul r s

theorem largeCharacterSectionProduct_smul_left
    (r : (coefficientRing X K).obj.obj (op V))
    (s : (characterSheaf a χ).val.obj (op V))
    (t : (characterSheaf a ψ).val.obj (op V)) :
    largeCharacterSectionProduct a χ ψ V (r • s) t =
      r • largeCharacterSectionProduct a χ ψ V s t := by
  apply largeCharacterSection_injective a (χ * ψ) V
  simp only [largeCharacterSectionProduct_section, largeCharacterSection_smul, mul_assoc]

theorem largeCharacterSectionProduct_smul_right
    (r : (coefficientRing X K).obj.obj (op V))
    (s : (characterSheaf a χ).val.obj (op V))
    (t : (characterSheaf a ψ).val.obj (op V)) :
    largeCharacterSectionProduct a χ ψ V s (r • t) =
      r • largeCharacterSectionProduct a χ ψ V s t := by
  apply largeCharacterSection_injective a (χ * ψ) V
  simp only [largeCharacterSectionProduct_section, largeCharacterSection_smul]
  exact mul_left_comm _ _ _

def largeCharacterSectionProductBilinear :
    (characterSheaf a χ).val.obj (op V) →ₗ[(coefficientRing X K).obj.obj (op V)]
      ((characterSheaf a ψ).val.obj (op V) →ₗ[(coefficientRing X K).obj.obj (op V)]
        (characterSheaf a (χ * ψ)).val.obj (op V)) where
  toFun s :=
    { toFun := largeCharacterSectionProduct a χ ψ V s
      map_add' := largeCharacterSectionProduct_add_right a χ ψ V s
      map_smul' r t := largeCharacterSectionProduct_smul_right a χ ψ V r s t }
  map_add' s s' := LinearMap.ext (largeCharacterSectionProduct_add_left a χ ψ V s s')
  map_smul' r s := LinearMap.ext (largeCharacterSectionProduct_smul_left a χ ψ V r s)

end Ladic
