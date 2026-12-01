/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CharacterSectionProductRestriction
public import Ladic.CoefficientTensor
public import Ladic.ModuleTensorSections

/-! A morphism from the sheafified tensor of two character sheaves to the
product-character sheaf. Coefficients are enlarged by the functor before
sheafification. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite MonoidalCategory
open scoped TensorProduct
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {U : X.ProEt} {G : Type u} [Group G] [Finite G]
  {K : Type u} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  (a : G →* Aut U) (χ ψ : G →* Kˣ)

local instance liftedCharacterSectionCoefficientCommRing (V : X.ProEt) :
    CommRing ((coefficientRing X (ULift.{u+1} K)).obj.obj (op V)) :=
  inferInstanceAs (CommRing C(V.left, ULift.{u+1} K))

def liftedCharacterSectionProductBilinear (V : X.ProEt) :
    (liftCoefficientModule (characterSheaf a χ)).val.obj (op V) →ₗ[
      (coefficientRing X (ULift.{u+1} K)).obj.obj (op V)]
      ((liftCoefficientModule (characterSheaf a ψ)).val.obj (op V) →ₗ[
        (coefficientRing X (ULift.{u+1} K)).obj.obj (op V)]
        (liftCoefficientModule (characterSheaf a (χ * ψ))).val.obj (op V)) where
  toFun s :=
    { toFun := fun t => ULift.up (characterSectionProduct a χ ψ V s.down t.down)
      map_add' t t' := congrArg ULift.up
        (characterSectionProduct_add_right a χ ψ V s.down t.down t'.down)
      map_smul' r t := by
        apply ULift.ext
        exact characterSectionProduct_smul_right a χ ψ V
          (continuousCoefficientLiftEquiv r) s.down t.down }
  map_add' s s' := by
    apply LinearMap.ext
    intro t
    exact congrArg ULift.up
      (characterSectionProduct_add_left a χ ψ V s.down s'.down t.down)
  map_smul' r s := by
    apply LinearMap.ext
    intro t
    apply ULift.ext
    exact characterSectionProduct_smul_left a χ ψ V
      (continuousCoefficientLiftEquiv r) s.down t.down

def characterTensorProductPresheafMap :
    PresheafOfModules.Monoidal.tensorObj
        (R := coefficientCommRingPresheaf X (ULift.{u+1} K))
        (liftCoefficientModule (characterSheaf a χ)).val
        (liftCoefficientModule (characterSheaf a ψ)).val ⟶
      (liftCoefficientModule (characterSheaf a (χ * ψ))).val where
  app V := ModuleCat.ofHom
    (X := (PresheafOfModules.Monoidal.tensorObj
      (R := coefficientCommRingPresheaf X (ULift.{u+1} K))
      (liftCoefficientModule (characterSheaf a χ)).val
      (liftCoefficientModule (characterSheaf a ψ)).val).obj V)
    (Y := (liftCoefficientModule (characterSheaf a (χ * ψ))).val.obj V)
    (TensorProduct.lift (liftedCharacterSectionProductBilinear a χ ψ V.unop))
  naturality {V W} f := ModuleCat.MonoidalCategory.tensor_ext (fun s t => by
    dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    have hm := PresheafOfModules.Monoidal.tensorObj_map_tmul
      (R := coefficientCommRingPresheaf X (ULift.{u+1} K))
      (M₁ := (liftCoefficientModule (characterSheaf a χ)).val)
      (M₂ := (liftCoefficientModule (characterSheaf a ψ)).val) f s t
    erw [hm]
    change ULift.up (characterSectionProduct a χ ψ W.unop
        ((characterSheaf a χ).val.map f s.down)
        ((characterSheaf a ψ).val.map f t.down)) =
      ULift.up ((characterSheaf a (χ * ψ)).val.map f
        (characterSectionProduct a χ ψ V.unop s.down t.down))
    exact congrArg ULift.up (characterSectionProduct_restrict a χ ψ f.unop s.down t.down).symm)

def characterTensorProductHom :
    coefficientTensor (characterSheaf a χ) (characterSheaf a ψ) ⟶
      liftCoefficientModule (characterSheaf a (χ * ψ)) :=
  (moduleTensorHomEquiv
    (R := coefficientCommRingPresheaf X (ULift.{u+1} K))
    (hR := (coefficientRing X (ULift.{u+1} K)).property)
    (liftCoefficientModule (characterSheaf a χ))
    (liftCoefficientModule (characterSheaf a ψ))
    (liftCoefficientModule (characterSheaf a (χ * ψ)))).symm
      (characterTensorProductPresheafMap a χ ψ)

theorem characterTensorProductHom_unit :
    moduleTensorUnit (R := coefficientCommRingPresheaf X (ULift.{u+1} K))
        (liftCoefficientModule (characterSheaf a χ))
        (liftCoefficientModule (characterSheaf a ψ)) ≫
      (characterTensorProductHom a χ ψ).val =
        characterTensorProductPresheafMap a χ ψ :=
  moduleTensorUnit_desc
    (R := coefficientCommRingPresheaf X (ULift.{u+1} K))
    (hR := (coefficientRing X (ULift.{u+1} K)).property)
    (liftCoefficientModule (characterSheaf a χ))
    (liftCoefficientModule (characterSheaf a ψ))
    (liftCoefficientModule (characterSheaf a (χ * ψ)))
    (characterTensorProductPresheafMap a χ ψ)

end Ladic
