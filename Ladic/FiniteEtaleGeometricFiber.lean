/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.FieldTheory.IsSepClosed

/-! The category of finite étale schemes over a scheme and its geometric
fiber functor. Its automorphism group is the defining group of the étale
fundamental group. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def finiteEtaleProperty : MorphismProperty Scheme.{u} :=
  fun _ _ f => IsFinite f ∧ Etale f

abbrev FiniteEtaleOver (X : Scheme.{u}) :=
  MorphismProperty.Over finiteEtaleProperty ⊤ X

def finiteEtaleGeometricFiber {X : Scheme.{u}} {Ω : Type u} [Field Ω]
    (ξ : Spec (.of Ω) ⟶ X) : FiniteEtaleOver X ⥤ Type u where
  obj Y := {p : Spec (.of Ω) ⟶ Y.left // p ≫ Y.hom = ξ}
  map f := TypeCat.ofHom (fun p => ⟨p.val ≫ f.hom.left, by
    rw [Category.assoc, MorphismProperty.Over.w f]
    exact p.property⟩)
  map_id Y := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    change p.val ≫ 𝟙 Y.left = p.val
    exact Category.comp_id _
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    change p.val ≫ (f.hom.left ≫ g.hom.left) = (p.val ≫ f.hom.left) ≫ g.hom.left
    exact (Category.assoc _ _ _).symm

abbrev FiniteEtaleFundamentalGroup {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (.of Ω) ⟶ X) := Aut (finiteEtaleGeometricFiber ξ)

def finiteEtaleFiberPrecompose {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (.of Ω) ⟶ X) (s : Spec (.of Ω) ≅ Spec (.of Ω))
    (hs : s.hom ≫ ξ = ξ) : FiniteEtaleFundamentalGroup ξ where
  hom := {
    app Y := TypeCat.ofHom (fun p => ⟨s.hom ≫ p.val, by rw [Category.assoc, p.property]; exact hs⟩)
    naturality {Y Z} f := by
      apply ConcreteCategory.hom_ext
      intro p
      apply Subtype.ext
      change s.hom ≫ (p.val ≫ f.hom.left) = (s.hom ≫ p.val) ≫ f.hom.left
      exact (Category.assoc _ _ _).symm }
  inv := {
    app Y := TypeCat.ofHom (fun p => ⟨s.inv ≫ p.val, by
      rw [Category.assoc, p.property]
      have he := congrArg (fun t => s.inv ≫ t) hs
      simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using he.symm⟩)
    naturality {Y Z} f := by
      apply ConcreteCategory.hom_ext
      intro p
      apply Subtype.ext
      change s.inv ≫ (p.val ≫ f.hom.left) = (s.inv ≫ p.val) ≫ f.hom.left
      exact (Category.assoc _ _ _).symm }
  hom_inv_id := by
    apply NatTrans.ext
    funext Y
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    change s.inv ≫ (s.hom ≫ p.val) = p.val
    exact s.inv_hom_id_assoc p.val
  inv_hom_id := by
    apply NatTrans.ext
    funext Y
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    change s.hom ≫ (s.inv ≫ p.val) = p.val
    exact s.hom_inv_id_assoc p.val

theorem finiteEtaleFiberPrecompose_apply {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (.of Ω) ⟶ X) (s : Spec (.of Ω) ≅ Spec (.of Ω))
    (hs : s.hom ≫ ξ = ξ) (Y : FiniteEtaleOver X)
    (p : (finiteEtaleGeometricFiber ξ).obj Y) :
    ((finiteEtaleFiberPrecompose ξ s hs).hom.app Y p).val = s.hom ≫ p.val := rfl

end Ladic
