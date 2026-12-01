/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.RightDerivedExactPostcomp
import Ladic.RightDerivedAdditive
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! Right-derived sections commute with finite pointwise products of
coefficient modules. The coordinate maps are the derived projections. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Katz.FiniteCompact
universe u v
variable {C : Type*} [Category* C] {E : Type u} [CommRing E] {I : Type}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def family (F : I → C ⥤ ModuleCat.{v} E) : C ⥤ ModuleCat.{v} E where
  obj M := ModuleCat.of E (∀ i, (F i).obj M)
  map f := ModuleCat.ofHom (LinearMap.pi (fun i => ((F i).map f).hom.comp (LinearMap.proj i)))
  map_id _ := by ext x i; change (F i).map (𝟙 _) (x i) = x i; simp
  map_comp f g := by ext x i; change ((F i).map (f ≫ g)) (x i) = _; simp

variable (F : I → C ⥤ ModuleCat.{v} E)

def projection (i : I) : family F ⟶ F i where
  app M := ModuleCat.ofHom (LinearMap.proj i)
  naturality _ _ _ := rfl

def inclusion [DecidableEq I] (i : I) : F i ⟶ family F where
  app M := ModuleCat.ofHom (LinearMap.single E (fun j => (F j).obj M) i)
  naturality M N f := by
    ext x
    funext j
    change Pi.single (M := fun j => (F j).obj N) i ((F i).map f x) j = (F j).map f (Pi.single (M := fun j => (F j).obj M) i x j)
    by_cases h : i = j
    · subst j; simp
    · simp [Pi.single_eq_of_ne (Ne.symm h)]

@[simp] theorem inclusion_projection [DecidableEq I] (i : I) :
    inclusion F i ≫ projection F i = 𝟙 _ := by
  ext M x
  exact Pi.single_eq_same (M := fun j => (F j).obj M) i x

@[simp] theorem inclusion_projection_ne [DecidableEq I] {i j : I} (h : i ≠ j) :
    inclusion F i ≫ projection F j = 0 := by
  ext M x
  exact Pi.single_eq_of_ne (M := fun j => (F j).obj M) (Ne.symm h) x

variable [Abelian C] [∀ i, (F i).Additive]

instance family_additive : (family F).Additive where
  map_add := by
    intro X Y f g
    ext x
    funext i
    change (F i).map (f + g) (x i) = _
    rw [Functor.map_add]
    rfl

theorem sum_projection_inclusion [Fintype I] [DecidableEq I] :
    ∑ i, projection F i ≫ inclusion F i = 𝟙 _ := by
  ext M x
  funext i
  change ((∑ j, (projection F j ≫ inclusion F j)).app M).hom x i = x i
  simp only [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  change (∑ j, Pi.single (M := fun j => (F j).obj M) j (x j)) i = x i
  rw [LinearMap.sum_single_apply]

section Derived
variable [HasInjectiveResolutions C]

private theorem derived_add {A B : C ⥤ ModuleCat.{v} E} [A.Additive] [B.Additive] (f g : A ⟶ B) (n : ℕ) :
    (f+g).rightDerived n = f.rightDerived n + g.rightDerived n := by
  ext M
  rw [NatTrans.app_add]
  let R := injectiveResolution M
  rw [R.rightDerived_app_eq (f+g) n,R.rightDerived_app_eq f n,R.rightDerived_app_eq g n]
  have h : (NatTrans.mapHomologicalComplex (f+g) _).app R.cocomplex =
      (NatTrans.mapHomologicalComplex f _).app R.cocomplex + (NatTrans.mapHomologicalComplex g _).app R.cocomplex := rfl
  rw [h,Functor.map_add,Preadditive.add_comp,Preadditive.comp_add]

private theorem derived_zero {A B : C ⥤ ModuleCat.{v} E} [A.Additive] [B.Additive] (n : ℕ) :
    (0 : A ⟶ B).rightDerived n = 0 := by
  have h := derived_add (0 : A ⟶ B) 0 n
  simpa only [zero_add, left_eq_add] using h

private theorem derived_sum {A B : C ⥤ ModuleCat.{v} E} [A.Additive] [B.Additive] (n : ℕ)
    {J : Type*} (s : Finset J) (f : J → (A ⟶ B)) :
    (∑ i ∈ s, f i).rightDerived n = ∑ i ∈ s, (f i).rightDerived n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [derived_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,derived_add,ih]

variable [Fintype I]

def derivedProduct (n : ℕ) (M : C) :
    ((family F).rightDerived n).obj M ≃ₗ[E] (∀ i, ((F i).rightDerived n).obj M) := by
  classical
  let proj (i : I) := ((projection F i).rightDerived n).app M
  let inc (i : I) := ((inclusion F i).rightDerived n).app M
  let forward := LinearMap.pi (fun i => (proj i).hom)
  let back := (∑ i, (inc i).hom.comp (LinearMap.proj i))
  refine LinearEquiv.ofLinear forward back ?_ ?_
  · apply LinearMap.ext
    intro x
    funext i
    change proj i (back x) = x i
    rw [show back x = ∑ j, inc j (x j) from by simp [back,LinearMap.sum_apply],map_sum]
    rw [Finset.sum_eq_single i]
    · have eq := congrArg (fun f => (f : F i ⟶ F i).rightDerived n) (inclusion_projection F i)
      rw [NatTrans.rightDerived_comp,NatTrans.rightDerived_id] at eq
      exact ConcreteCategory.congr_hom (congrArg (fun h => h.app M) eq) (x i)
    · intro j _ ne
      have eq := congrArg (fun f => (f : F j ⟶ F i).rightDerived n) (inclusion_projection_ne F ne)
      rw [NatTrans.rightDerived_comp,derived_zero] at eq
      exact ConcreteCategory.congr_hom (congrArg (fun h => h.app M) eq) (x j)
    · simp
  · apply LinearMap.ext
    intro x
    have eq := congrArg (fun f => (f : family F ⟶ family F).rightDerived n) (sum_projection_inclusion F)
    rw [derived_sum,NatTrans.rightDerived_id] at eq
    simp only [NatTrans.rightDerived_comp] at eq
    have h := ConcreteCategory.congr_hom (congrArg (fun a => a.app M) eq) x
    change ((∑ i, ((projection F i).rightDerived n ≫ (inclusion F i).rightDerived n)).app M).hom x = x at h
    simp only [NatTrans.app_sum,ModuleCat.hom_sum,LinearMap.sum_apply] at h
    simpa [back,forward,proj,inc,LinearMap.sum_apply] using h

theorem derivedProduct_apply (n : ℕ) (M : C) (x) (i : I) :
    derivedProduct F n M x i = ((projection F i).rightDerived n).app M x := rfl

end Derived
end Katz.FiniteCompact
