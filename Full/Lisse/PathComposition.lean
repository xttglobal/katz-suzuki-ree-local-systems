/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PointedLisseFunctoriality
import Ladic.FiniteEtaleNativeFundamentalComposition

/-!
# Composing pullbacks with étale paths

`Katz.pullbackWithPath f y z iF ∘ Katz.pullbackWithPath p x y ip` is a single
`Katz.pullbackWithPath (p ≫ f) x z γ` for an explicit finite étale path `γ`: only the paths on
the target matter, not the intermediate scheme. Pure finite étale Galois-category algebra; no
hypothesis.
-/

noncomputable section
namespace Katz.FullLisse
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem eqToIso_fiber_hom_val {X : Scheme} {Ω : Type} [Field Ω]
    {a b : Spec (.of Ω) ⟶ X} (h : a = b) (Y : FiniteEtaleOver X)
    (v : (finiteEtaleGeometricFiber a).obj Y) :
    ((eqToIso (congrArg finiteEtaleGeometricFiber h)).hom.app Y v).val = v.val := by
  subst h; rfl

theorem eqToIso_fiber_inv_val {X : Scheme} {Ω : Type} [Field Ω]
    {a b : Spec (.of Ω) ⟶ X} (h : a = b) (Y : FiniteEtaleOver X)
    (v : (finiteEtaleGeometricFiber b).obj Y) :
    ((eqToIso (congrArg finiteEtaleGeometricFiber h)).inv.app Y v).val = v.val := by
  subst h; rfl

theorem autMulEquivOfIso_trans {C : Type*} [Category C] {A B D : C} (b : A ≅ B) (a : B ≅ D)
    (σ : Aut A) :
    Aut.autMulEquivOfIso a (Aut.autMulEquivOfIso b σ) = Aut.autMulEquivOfIso (b ≪≫ a) σ := by
  apply Iso.ext
  simp [Aut.autMulEquivOfIso]

/-- Transport of an étale path along base change by `f`. -/
def baseChangePath {Y Z : Scheme} {Ω Ω₁ : Type} [Field Ω] [Field Ω₁] (f : Y ⟶ Z)
    {a : Spec (.of Ω) ⟶ Y} {y : Spec (.of Ω₁) ⟶ Y}
    (ip : finiteEtaleGeometricFiber a ≅ finiteEtaleGeometricFiber y) :
    finiteEtaleGeometricFiber (a ≫ f) ≅ finiteEtaleGeometricFiber (y ≫ f) :=
  (finiteEtaleBaseChangeFiberIso f a).symm ≪≫ Functor.isoWhiskerLeft (finiteEtaleBaseChange f) ip ≪≫
    finiteEtaleBaseChangeFiberIso f y

theorem baseChangeMap_conj {Y Z : Scheme} {Ω Ω₁ : Type} [Field Ω] [IsSepClosed Ω]
    [Field Ω₁] [IsSepClosed Ω₁] (f : Y ⟶ Z)
    {a : Spec (.of Ω) ⟶ Y} {y : Spec (.of Ω₁) ⟶ Y}
    (ip : finiteEtaleGeometricFiber a ≅ finiteEtaleGeometricFiber y)
    (τ : FiniteEtaleFundamentalGroup a) :
    finiteEtaleBaseChangeFundamentalGroupMap f y (Aut.autMulEquivOfIso ip τ) =
      Aut.autMulEquivOfIso (baseChangePath f ip) (finiteEtaleBaseChangeFundamentalGroupMap f a τ) := by
  apply Iso.ext
  apply NatTrans.ext
  funext W
  simp [finiteEtaleBaseChangeFundamentalGroupMap, Aut.autMulEquivOfIso, baseChangePath,
    Functor.mapAut]
  rfl

theorem baseChangeMap_comp {X Y Z : Scheme} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (p : X ⟶ Y) (f : Y ⟶ Z) (x : Spec (.of Ω) ⟶ X) (σ : FiniteEtaleFundamentalGroup x) :
    finiteEtaleBaseChangeFundamentalGroupMap f (x ≫ p) (finiteEtaleBaseChangeFundamentalGroupMap p x σ) =
      Aut.autMulEquivOfIso (eqToIso (congrArg finiteEtaleGeometricFiber (Category.assoc x p f).symm))
        (finiteEtaleBaseChangeFundamentalGroupMap (p ≫ f) x σ) := by
  apply Iso.ext
  apply NatTrans.ext
  funext W
  apply ConcreteCategory.hom_ext
  intro v
  apply Subtype.ext
  rw [finiteEtaleBaseChangeFundamentalGroupMap_composition_apply]
  change _ = ((eqToIso (congrArg finiteEtaleGeometricFiber (Category.assoc x p f).symm)).hom.app W
    ((finiteEtaleBaseChangeFundamentalGroupMap (p ≫ f) x σ).hom.app W
      ((eqToIso (congrArg finiteEtaleGeometricFiber (Category.assoc x p f).symm)).inv.app W v))).val
  rw [eqToIso_fiber_hom_val]
  have hv : (eqToIso (congrArg finiteEtaleGeometricFiber (Category.assoc x p f).symm)).inv.app W v =
      ⟨v.val, v.property.trans (Category.assoc x p f)⟩ :=
    Subtype.ext (eqToIso_fiber_inv_val (Category.assoc x p f).symm W v)
  rw [hv]
  rfl

/-- The composite path of two pullbacks with paths. -/
def compPath {X Y Z : Scheme} {Ω Ω₁ Ω₂ : Type} [Field Ω] [Field Ω₁] [Field Ω₂]
    (p : X ⟶ Y) (f : Y ⟶ Z) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω₁) ⟶ Y)
    (z : Spec (.of Ω₂) ⟶ Z)
    (ip : finiteEtaleGeometricFiber (x ≫ p) ≅ finiteEtaleGeometricFiber y)
    (iF : finiteEtaleGeometricFiber (y ≫ f) ≅ finiteEtaleGeometricFiber z) :
    finiteEtaleGeometricFiber (x ≫ p ≫ f) ≅ finiteEtaleGeometricFiber z :=
  eqToIso (congrArg finiteEtaleGeometricFiber (Category.assoc x p f).symm) ≪≫
    baseChangePath f ip ≪≫ iF

/-- **Two pullbacks with paths compose to one pullback with a path.** -/
theorem pullbackWithPath_comp {X Y Z : Scheme} {Ω Ω₁ Ω₂ : Type} [Field Ω] [IsAlgClosed Ω]
    [Field Ω₁] [IsAlgClosed Ω₁] [Field Ω₂] [IsAlgClosed Ω₂]
    (p : X ⟶ Y) (f : Y ⟶ Z) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω₁) ⟶ Y)
    (z : Spec (.of Ω₂) ⟶ Z)
    (ip : finiteEtaleGeometricFiber (x ≫ p) ≅ finiteEtaleGeometricFiber y)
    (iF : finiteEtaleGeometricFiber (y ≫ f) ≅ finiteEtaleGeometricFiber z) :
    (pullbackWithPath f y z iF).comp (pullbackWithPath p x y ip) =
      pullbackWithPath (p ≫ f) x z (compPath p f x y z ip iF) := by
  apply MonoidHom.ext
  intro σ
  simp only [MonoidHom.comp_apply, pullbackWithPath, MulEquiv.coe_toMonoidHom]
  rw [baseChangeMap_conj, baseChangeMap_comp, autMulEquivOfIso_trans, autMulEquivOfIso_trans]
  rfl

end Katz.FullLisse
