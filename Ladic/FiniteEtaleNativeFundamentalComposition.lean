/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleBaseChangeFiber

/-! Composition of finite étale fundamental-group maps. The comparison
uses the iterated pullback morphism, and native naturality supplies
equality on every cover and geometric point. The geometric points are
explicitly reassociated, avoiding an assumed functoriality law or
replacement fundamental group. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {W X Z : Scheme.{u}} (f : Z ⟶ X) (g : X ⟶ W)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ Z)

def finiteEtaleIteratedBaseChangeComparison (Y : FiniteEtaleOver W) :
    (finiteEtaleBaseChange f).obj ((finiteEtaleBaseChange g).obj Y) ⟶
      (finiteEtaleBaseChange (f ≫ g)).obj Y :=
  MorphismProperty.Over.homMk
    (pullback.lift
      (pullback.fst (pullback.snd Y.hom g) f ≫ pullback.fst Y.hom g)
      (pullback.snd (pullback.snd Y.hom g) f) (by
        rw [Category.assoc, pullback.condition, ← Category.assoc,
          pullback.condition, Category.assoc])) (by
    change pullback.lift _ _ _ ≫ pullback.snd Y.hom (f ≫ g) =
      pullback.snd (pullback.snd Y.hom g) f
    exact pullback.lift_snd _ _ _)

/-- The geometric-fiber comparison sends the iterated lift of a point to its
direct lift along the composite base change. -/
theorem finiteEtaleIteratedBaseChangeComparison_fiber
    (Y : FiniteEtaleOver W)
    (v : (finiteEtaleGeometricFiber ((ξ ≫ f) ≫ g)).obj Y) :
    (finiteEtaleGeometricFiber ξ).map (finiteEtaleIteratedBaseChangeComparison f g Y)
      ((finiteEtaleBaseChangeFiberEquiv f ξ ((finiteEtaleBaseChange g).obj Y)).symm
        ((finiteEtaleBaseChangeFiberEquiv g (ξ ≫ f) Y).symm v)) =
      (finiteEtaleBaseChangeFiberEquiv (f ≫ g) ξ Y).symm
        ⟨v.val, v.property.trans (Category.assoc ξ f g)⟩ := by
  let U := (finiteEtaleBaseChange g).obj Y
  let u := (finiteEtaleBaseChangeFiberEquiv g (ξ ≫ f) Y).symm v
  let w := (finiteEtaleBaseChangeFiberEquiv f ξ U).symm u
  let v' : (finiteEtaleGeometricFiber (ξ ≫ (f ≫ g))).obj Y :=
    ⟨v.val, v.property.trans (Category.assoc ξ f g)⟩
  let z := (finiteEtaleBaseChangeFiberEquiv (f ≫ g) ξ Y).symm v'
  have hwu : w.val ≫ pullback.fst (pullback.snd Y.hom g) f = u.val :=
    congrArg Subtype.val ((finiteEtaleBaseChangeFiberEquiv f ξ U).apply_symm_apply u)
  have huv : u.val ≫ pullback.fst Y.hom g = v.val :=
    congrArg Subtype.val ((finiteEtaleBaseChangeFiberEquiv g (ξ ≫ f) Y).apply_symm_apply v)
  have hzv : z.val ≫ pullback.fst Y.hom (f ≫ g) = v.val :=
    congrArg Subtype.val ((finiteEtaleBaseChangeFiberEquiv (f ≫ g) ξ Y).apply_symm_apply v')
  apply Subtype.ext
  apply pullback.hom_ext
  · change (w.val ≫ pullback.lift
        (pullback.fst (pullback.snd Y.hom g) f ≫ pullback.fst Y.hom g)
        (pullback.snd (pullback.snd Y.hom g) f) _) ≫
      pullback.fst Y.hom (f ≫ g) = z.val ≫ pullback.fst Y.hom (f ≫ g)
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hwu, huv, hzv]
  · change (w.val ≫ pullback.lift
        (pullback.fst (pullback.snd Y.hom g) f ≫ pullback.fst Y.hom g)
        (pullback.snd (pullback.snd Y.hom g) f) _) ≫
      pullback.snd Y.hom (f ≫ g) = z.val ≫ pullback.snd Y.hom (f ≫ g)
    rw [Category.assoc, pullback.lift_snd]
    exact w.property.trans z.property.symm

/-- Fundamental-group base change composes on every finite étale scheme
point, including the explicit reassociation of its basepoint. -/
theorem finiteEtaleBaseChangeFundamentalGroupMap_composition_apply
    (α : FiniteEtaleFundamentalGroup ξ) (Y : FiniteEtaleOver W)
    (v : (finiteEtaleGeometricFiber ((ξ ≫ f) ≫ g)).obj Y) :
    ((finiteEtaleBaseChangeFundamentalGroupMap g (ξ ≫ f)
      (finiteEtaleBaseChangeFundamentalGroupMap f ξ α)).hom.app Y v).val =
    ((finiteEtaleBaseChangeFundamentalGroupMap (f ≫ g) ξ α).hom.app Y
      ⟨v.val, v.property.trans (Category.assoc ξ f g)⟩).val := by
  let R := (finiteEtaleBaseChange f).obj ((finiteEtaleBaseChange g).obj Y)
  let Q := (finiteEtaleBaseChange (f ≫ g)).obj Y
  let w := (finiteEtaleBaseChangeFiberEquiv f ξ ((finiteEtaleBaseChange g).obj Y)).symm
    ((finiteEtaleBaseChangeFiberEquiv g (ξ ≫ f) Y).symm v)
  let z := (finiteEtaleBaseChangeFiberEquiv (f ≫ g) ξ Y).symm
    ⟨v.val, v.property.trans (Category.assoc ξ f g)⟩
  let a := finiteEtaleIteratedBaseChangeComparison f g Y
  have hv : (finiteEtaleGeometricFiber ξ).map a w = z :=
    finiteEtaleIteratedBaseChangeComparison_fiber f g ξ Y v
  have hn := ConcreteCategory.congr_hom (α.hom.naturality a) w
  change α.hom.app Q ((finiteEtaleGeometricFiber ξ).map a w) =
    (finiteEtaleGeometricFiber ξ).map a (α.hom.app R w) at hn
  rw [hv] at hn
  have hnval := congrArg Subtype.val hn
  change (α.hom.app Q z).val = (α.hom.app R w).val ≫ a.hom.left at hnval
  have hproj := congrArg (fun b => b ≫ pullback.fst Y.hom (f ≫ g)) hnval
  rw [Category.assoc] at hproj
  change (α.hom.app Q z).val ≫ pullback.fst Y.hom (f ≫ g) =
    (α.hom.app R w).val ≫ (pullback.lift
      (pullback.fst (pullback.snd Y.hom g) f ≫ pullback.fst Y.hom g)
      (pullback.snd (pullback.snd Y.hom g) f) _ ≫
        pullback.fst Y.hom (f ≫ g)) at hproj
  rw [pullback.lift_fst, ← Category.assoc] at hproj
  simp only [finiteEtaleBaseChangeFundamentalGroupMap_apply]
  exact hproj.symm

end Ladic
