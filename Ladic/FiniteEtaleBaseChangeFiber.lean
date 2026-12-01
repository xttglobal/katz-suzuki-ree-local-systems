/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleGeometricFiber
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Whiskering

/-! Base change of finite étale schemes and its geometric fiber. The
fiber comparison is the pullback universal property, natural in every
finite étale object. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
variable {X Z : Scheme.{u}} (f : Z ⟶ X)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def finiteEtaleBaseChange : FiniteEtaleOver X ⥤ FiniteEtaleOver Z where
  obj Y := by
    letI : IsFinite Y.hom := Y.prop.1
    letI : Etale Y.hom := Y.prop.2
    exact MorphismProperty.Over.mk ⊤ (pullback.snd Y.hom f)
      ⟨inferInstance, inferInstance⟩
  map {Y W} a := MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst Y.hom f ≫ a.hom.left)
      (pullback.snd Y.hom f) (by
        rw [Category.assoc, MorphismProperty.Over.w, pullback.condition])) (by simp)
  map_id Y := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext <;> simp
  map_comp a b := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext <;> simp [Category.assoc]

def finiteEtaleBaseChangeFiberEquiv {Ω : Type u} [Field Ω]
    (ξ : Spec (.of Ω) ⟶ Z) (Y : FiniteEtaleOver X) :
    (finiteEtaleGeometricFiber ξ).obj ((finiteEtaleBaseChange f).obj Y) ≃
      (finiteEtaleGeometricFiber (ξ ≫ f)).obj Y where
  toFun p := ⟨p.val ≫ pullback.fst Y.hom f, by
    have hp := p.property
    change p.val ≫ pullback.snd Y.hom f = ξ at hp
    rw [Category.assoc, pullback.condition, ← Category.assoc, hp]⟩
  invFun p := ⟨pullback.lift p.val ξ p.property, by
    change pullback.lift p.val ξ p.property ≫ pullback.snd Y.hom f = ξ
    exact pullback.lift_snd _ _ _⟩
  left_inv p := by
    have hp := p.property
    change p.val ≫ pullback.snd Y.hom f = ξ at hp
    apply Subtype.ext
    apply pullback.hom_ext <;> simp only [pullback.lift_fst, pullback.lift_snd]
    exact hp.symm
  right_inv p := by
    apply Subtype.ext
    simp

theorem finiteEtaleBaseChangeFiberEquiv_val {Ω : Type u} [Field Ω]
    (ξ : Spec (.of Ω) ⟶ Z) (Y : FiniteEtaleOver X)
    (p : (finiteEtaleGeometricFiber ξ).obj ((finiteEtaleBaseChange f).obj Y)) :
    (finiteEtaleBaseChangeFiberEquiv f ξ Y p).val =
      p.val ≫ pullback.fst Y.hom f := rfl

def finiteEtaleBaseChangeFiberIso {Ω : Type u} [Field Ω]
    (ξ : Spec (.of Ω) ⟶ Z) :
    finiteEtaleBaseChange f ⋙ finiteEtaleGeometricFiber ξ ≅
      finiteEtaleGeometricFiber (ξ ≫ f) :=
  NatIso.ofComponents (fun Y => (finiteEtaleBaseChangeFiberEquiv f ξ Y).toIso)
    (by
      intro Y W a
      apply ConcreteCategory.hom_ext
      intro p
      apply Subtype.ext
      change (p.val ≫ pullback.lift
          (pullback.fst Y.hom f ≫ a.hom.left) (pullback.snd Y.hom f) _) ≫
        pullback.fst W.hom f = (p.val ≫ pullback.fst Y.hom f) ≫ a.hom.left
      rw [Category.assoc, pullback.lift_fst, Category.assoc])

def finiteEtaleBaseChangeFundamentalGroupMap {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (.of Ω) ⟶ Z) :
    FiniteEtaleFundamentalGroup ξ →* FiniteEtaleFundamentalGroup (ξ ≫ f) :=
  (Aut.autMulEquivOfIso (finiteEtaleBaseChangeFiberIso f ξ)).toMonoidHom.comp
    (Functor.mapAut (finiteEtaleGeometricFiber ξ)
      ((Functor.whiskeringLeft (FiniteEtaleOver X) (FiniteEtaleOver Z) (Type u)).obj
        (finiteEtaleBaseChange f)))

theorem finiteEtaleBaseChangeFundamentalGroupMap_apply {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ Z)
    (σ : FiniteEtaleFundamentalGroup ξ) (Y : FiniteEtaleOver X)
    (p : (finiteEtaleGeometricFiber (ξ ≫ f)).obj Y) :
    ((finiteEtaleBaseChangeFundamentalGroupMap f ξ σ).hom.app Y p).val =
      (σ.hom.app ((finiteEtaleBaseChange f).obj Y)
        ((finiteEtaleBaseChangeFiberEquiv f ξ Y).symm p)).val ≫
          pullback.fst Y.hom f := rfl

theorem finiteEtaleBaseChangeFundamentalGroupMap_precompose {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ Z)
    (s : Spec (.of Ω) ≅ Spec (.of Ω)) (hs : s.hom ≫ ξ = ξ) :
    finiteEtaleBaseChangeFundamentalGroupMap f ξ
        (finiteEtaleFiberPrecompose ξ s hs) =
      finiteEtaleFiberPrecompose (ξ ≫ f) s (by rw [← Category.assoc, hs]) := by
  apply Iso.ext
  apply NatTrans.ext
  funext Y
  apply ConcreteCategory.hom_ext
  intro p
  apply Subtype.ext
  rw [finiteEtaleBaseChangeFundamentalGroupMap_apply,
    finiteEtaleFiberPrecompose_apply, finiteEtaleFiberPrecompose_apply]
  simp [finiteEtaleBaseChangeFiberEquiv, Category.assoc]

end Ladic
