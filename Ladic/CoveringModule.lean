/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.InvariantSheaf
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

@[expose] public section

/-! # Coefficient direct images and deck actions

For an object U of a site, construct the direct image of its coefficient
module from the slice site. Its sections at V are R(U × V). Automorphisms
of U act by inverse precomposition; the action laws are proved at the level
of sheaf morphisms. Coefficients from the base map canonically into fixed
sections. For the pro-étale coefficient ring, these are continuous
Z_l-valued functions on the fiber product object.

An arbitrary U need not be a cover or a torsor. This module does not assert
that the direct image is lisse, that the invariant coefficient map is an
isomorphism, or that any Gross/Katz object has been constructed. Those
conclusions require the appropriate geometric torsor and descent proofs.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w w'
namespace Ladic

variable {C : Type w} [Category.{w'} C] [HasBinaryProducts C]
  {J : GrothendieckTopology C} (R : Sheaf J RingCat.{v}) (U : C)

/-- Direct image of the coefficient module from the slice over a covering object.
At V its underlying sections are R(U × V), with R(V) acting by the second projection. -/
noncomputable def coveringModule : SheafOfModules.{v} R :=
  (SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := R) U)).obj
    (SheafOfModules.unit (R.over U))

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition by an endomorphism of the covering object. -/
noncomputable def coveringMap (f : U ⟶ U) : coveringModule R U ⟶ coveringModule R U where
  val.app V := by
    let M := (coveringModule R U).val.obj V
    letI : Module (R.obj.obj V) M := M.isModule
    exact @ModuleCat.ofHom (R.obj.obj V) _ M M
      (inferInstanceAs (AddCommGroup M)) M.isModule
      (inferInstanceAs (AddCommGroup M)) M.isModule {
      toFun := fun (s : (coveringModule R U).val.obj V) =>
        (show (coveringModule R U).val.obj V from
          (R.obj.map (prod.map f (𝟙 V.unop)).op).hom s)
      map_add' := by intros; simp
      map_smul' := by
        intro r s
        change R.obj.map (prod.map f (𝟙 V.unop)).op
          (R.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op r *
            (show R.obj.obj (Opposite.op (U ⨯ V.unop)) from s)) =
          R.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op r * R.obj.map (prod.map f (𝟙 V.unop)).op s
        rw [map_mul]
        congr 1
        change ((R.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op ≫
          R.obj.map (prod.map f (𝟙 V.unop)).op) r) = _
        rw [← R.obj.map_comp, ← op_comp, prod.map_snd, Category.comp_id] }
  val.naturality {V W} g := by
    ext s
    change R.obj.map (prod.map f (𝟙 W.unop)).op
      (R.obj.map (prod.map (𝟙 U) g.unop).op s) =
      R.obj.map (prod.map (𝟙 U) g.unop).op
        (R.obj.map (prod.map f (𝟙 V.unop)).op s)
    change (R.obj.map (prod.map (𝟙 U) g.unop).op ≫
      R.obj.map (prod.map f (𝟙 W.unop)).op) s =
      (R.obj.map (prod.map f (𝟙 V.unop)).op ≫
        R.obj.map (prod.map (𝟙 U) g.unop).op) s
    simp only [← R.obj.map_comp, ← op_comp, prod.map_map,
      Category.id_comp, Category.comp_id]

@[simp] theorem coveringMap_id : coveringMap R U (𝟙 U) = 𝟙 _ := by
  ext V s
  change R.obj.map (prod.map (𝟙 U) (𝟙 V.unop)).op s = s
  simp

@[simp] theorem coveringMap_comp (f g : U ⟶ U) :
    coveringMap R U (f ≫ g) = coveringMap R U g ≫ coveringMap R U f := by
  ext V s
  change R.obj.map (prod.map (f ≫ g) (𝟙 V.unop)).op s =
    R.obj.map (prod.map f (𝟙 V.unop)).op (R.obj.map (prod.map g (𝟙 V.unop)).op s)
  rw [prod.map_comp_id, op_comp, R.obj.map_comp]
  rfl

/-- A deck automorphism acts on the direct-image coefficient sheaf by
precomposition with its inverse. -/
noncomputable def coveringAut (α : Aut U) : Aut (coveringModule R U) where
  hom := coveringMap R U α.inv
  inv := coveringMap R U α.hom
  hom_inv_id := by rw [← coveringMap_comp, α.hom_inv_id, coveringMap_id]
  inv_hom_id := by rw [← coveringMap_comp, α.inv_hom_id, coveringMap_id]

/-- The inverse in `coveringAut` gives an action, rather than an anti-action. -/
noncomputable def coveringAutAction : Aut U →* Aut (coveringModule R U) where
  toFun := coveringAut R U
  map_one' := by
    apply Iso.ext
    exact coveringMap_id R U
  map_mul' α β := by
    apply Iso.ext
    exact coveringMap_comp R U α.inv β.inv

/-- A specified action on the covering object induces an action on its
coefficient direct image. Freeness, transitivity and local triviality of the
cover must still be proved when using this construction for a torsor. -/
noncomputable def coveringGroupAction {G : Type*} [Group G] (a : G →* Aut U) :
    G →* Aut (coveringModule R U) := (coveringAutAction R U).comp a

/-- Pulling a coefficient section up to the covering object. -/
noncomputable def coefficientToCoveringModule : SheafOfModules.unit R ⟶ coveringModule R U :=
  SheafOfModules.unitToPushforwardObjUnit (SheafOfModules.pushforwardOver (R := R) U)

@[reassoc (attr := simp)]
theorem coefficientToCoveringModule_fixed (f : U ⟶ U) :
    coefficientToCoveringModule R U ≫ coveringMap R U f = coefficientToCoveringModule R U := by
  apply SheafOfModules.Hom.ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  change (R.obj.map (prod.map f (𝟙 V.unop)).op)
    (R.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op s) =
    R.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op s
  change (R.obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op ≫
    R.obj.map (prod.map f (𝟙 V.unop)).op) s = _
  rw [← R.obj.map_comp, ← op_comp, prod.map_snd, Category.comp_id]

/-- Coefficients pulled up from the base define invariant sections.
For a torsor, identifying this morphism as an isomorphism is a further
sheaf-descent theorem; no such conclusion is built into this definition. -/
noncomputable def coefficientToCoveringInvariants {G : Type*} [Group G] [Finite G]
    (a : G →* Aut U) :
    SheafOfModules.unit R ⟶ invariantSheaf (coveringGroupAction R U a) :=
  invariantSheafLift _ (coefficientToCoveringModule R U)
    (fun g => coefficientToCoveringModule_fixed R U (a g).inv)

@[reassoc (attr := simp)]
theorem coefficientToCoveringInvariants_ι {G : Type*} [Group G] [Finite G]
    (a : G →* Aut U) :
    coefficientToCoveringInvariants R U a ≫ invariantSheafι _ =
      coefficientToCoveringModule R U := invariantSheafLift_ι _ _ _

end Ladic

namespace Ladic
/-- For a pro-étale object, direct-image sections are continuous
functions on the fiber product object of the small pro-étale site. -/
noncomputable def integralCoveringSectionsEquiv (X : Scheme.{u}) (ℓ : ℕ)
    [Fact ℓ.Prime] (U V : X.ProEt) :
    (coveringModule (integralCoefficients X ℓ) U).val.obj (Opposite.op V) ≃+
      C((U ⨯ V).left, ℤ_[ℓ]) := AddEquiv.refl _
end Ladic
