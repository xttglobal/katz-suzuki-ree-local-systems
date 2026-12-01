/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleBaseChangeFiber

/-! The arithmetic fundamental-group projection to the constant field is
split by a rational point. The maps are built from finite-etale scheme
pullback and geometric fibers; their retraction identity follows from
naturality on the iterated pullback object. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {k Ω : Type u} [Field k] [Field Ω] [IsSepClosed Ω]
  (p : X ⟶ Spec (.of k)) (s : Spec (.of k) ⟶ X) (hsp : s ≫ p = 𝟙 _)
  (ξ : Spec (.of Ω) ⟶ Spec (.of k))

def rationalPointConstantFiberIso :
    finiteEtaleGeometricFiber ((ξ ≫ s) ≫ p) ≅ finiteEtaleGeometricFiber ξ := by
  have hξ : (ξ ≫ s) ≫ p = ξ := by simp only [Category.assoc, hsp, Category.comp_id]
  exact NatIso.ofComponents (fun Y => (show
    (finiteEtaleGeometricFiber ((ξ ≫ s) ≫ p)).obj Y ≃
      (finiteEtaleGeometricFiber ξ).obj Y from {
      toFun v := ⟨v.val, v.property.trans hξ⟩
      invFun v := ⟨v.val, v.property.trans hξ.symm⟩
      left_inv v := Subtype.ext rfl
      right_inv v := Subtype.ext rfl }).toIso) (by
        intro Y Z a
        apply ConcreteCategory.hom_ext
        intro v
        apply Subtype.ext
        rfl)

/-- The structure map on finite-etale fundamental groups, with its
geometric point identified using the rational-point section. -/
def rationalPointArithmeticFundamentalGroupMap :
    FiniteEtaleFundamentalGroup (ξ ≫ s) →* FiniteEtaleFundamentalGroup ξ :=
  (Aut.autMulEquivOfIso (rationalPointConstantFiberIso p s hsp ξ)).toMonoidHom.comp
    (finiteEtaleBaseChangeFundamentalGroupMap p (ξ ≫ s))

/-- The rational point induces a section on arithmetic fundamental groups. -/
def rationalPointArithmeticFundamentalGroupSection :
    FiniteEtaleFundamentalGroup ξ →* FiniteEtaleFundamentalGroup (ξ ≫ s) :=
  finiteEtaleBaseChangeFundamentalGroupMap s ξ

def iteratedConstantProjection (Y : FiniteEtaleOver (Spec (.of k))) :
    (finiteEtaleBaseChange s).obj ((finiteEtaleBaseChange p).obj Y) ⟶ Y :=
  MorphismProperty.Over.homMk
    (pullback.fst ((finiteEtaleBaseChange p).obj Y).hom s ≫ pullback.fst Y.hom p) (by
      change (pullback.fst (pullback.snd Y.hom p) s ≫ pullback.fst Y.hom p) ≫ Y.hom =
        pullback.snd (pullback.snd Y.hom p) s
      rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
        Category.assoc, hsp, Category.comp_id])

include hsp

/-- The finite-etale constant-field projection followed by the rational-point
section is exactly the identity on the fiber-functor group. -/
theorem rationalPointArithmeticFundamentalGroup_retraction :
    (rationalPointArithmeticFundamentalGroupMap p s hsp ξ).comp
      (rationalPointArithmeticFundamentalGroupSection s ξ) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro α
  apply Iso.ext
  apply NatTrans.ext
  funext Y
  apply ConcreteCategory.hom_ext
  intro v
  apply Subtype.ext
  have hξ : (ξ ≫ s) ≫ p = ξ := by simp only [Category.assoc, hsp, Category.comp_id]
  let v' : (finiteEtaleGeometricFiber ((ξ ≫ s) ≫ p)).obj Y :=
    ⟨v.val, v.property.trans hξ.symm⟩
  let v₁ := (finiteEtaleBaseChangeFiberEquiv p (ξ ≫ s) Y).symm v'
  let v₂ := (finiteEtaleBaseChangeFiberEquiv s ξ
    ((finiteEtaleBaseChange p).obj Y)).symm v₁
  let a := iteratedConstantProjection p s hsp Y
  have hv : (finiteEtaleGeometricFiber ξ).map a v₂ = v := by
    apply Subtype.ext
    have hv₂ : v₂.val ≫ pullback.fst ((finiteEtaleBaseChange p).obj Y).hom s = v₁.val :=
      congrArg Subtype.val ((finiteEtaleBaseChangeFiberEquiv s ξ
        ((finiteEtaleBaseChange p).obj Y)).apply_symm_apply v₁)
    have hv₁ : v₁.val ≫ pullback.fst Y.hom p = v.val :=
      congrArg Subtype.val ((finiteEtaleBaseChangeFiberEquiv p (ξ ≫ s) Y).apply_symm_apply v')
    change (v₂.val ≫ (pullback.fst ((finiteEtaleBaseChange p).obj Y).hom s ≫
      pullback.fst Y.hom p)) = v.val
    rw [← Category.assoc, hv₂, hv₁]
  have hn := ConcreteCategory.congr_hom (α.hom.naturality a) v₂
  change α.hom.app Y ((finiteEtaleGeometricFiber ξ).map a v₂) =
    (finiteEtaleGeometricFiber ξ).map a (α.hom.app _ v₂) at hn
  rw [hv] at hn
  have hnval := congrArg Subtype.val hn
  change (α.hom.app _ v₂).val ≫
    (pullback.fst (pullback.snd Y.hom p) s ≫ pullback.fst Y.hom p) =
      (α.hom.app Y v).val
  exact hnval.symm

/-- The constant-field fundamental-group projection is surjective,
because its section is induced by the original rational point. -/
theorem rationalPointArithmeticFundamentalGroupMap_surjective :
    Function.Surjective (rationalPointArithmeticFundamentalGroupMap p s hsp ξ) := by
  intro α
  refine ⟨rationalPointArithmeticFundamentalGroupSection s ξ α, ?_⟩
  exact DFunLike.congr_fun (rationalPointArithmeticFundamentalGroup_retraction p s hsp ξ) α

end Ladic
