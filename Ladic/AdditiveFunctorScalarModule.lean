/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Module.Hom
public import Mathlib.Algebra.Module.RingHom

/-! Scalar actions induced by coefficient endomorphisms and an additive
functor. These actions use the underlying additive group. -/

@[expose] public noncomputable section
open CategoryTheory Limits
universe v u w t
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] [Preadditive C]
  {R : Type t} [Semiring R]

def scalarEndConjugate {M N : C} (e : M ≅ N) (ρ : R →+* End N) : R →+* End M where
  toFun r := e.hom ≫ ρ r ≫ e.inv
  map_one' := by simp only [map_one, End.one_def, Category.id_comp, Iso.hom_inv_id]
  map_mul' r s := by
    simp only [map_mul, End.mul_def, Category.assoc, Iso.inv_hom_id_assoc]
  map_zero' := by simp only [map_zero, comp_zero, zero_comp]
  map_add' r s := by
    rw [map_add]
    let fr : N ⟶ N := ρ r
    let fs : N ⟶ N := ρ s
    exact (congrArg (fun k : N ⟶ M => e.hom ≫ k)
      (Preadditive.add_comp N N M fr fs e.inv)).trans
        (Preadditive.comp_add M N M e.hom (fr ≫ e.inv) (fs ≫ e.inv))

@[reassoc]
theorem scalarEndConjugate_hom {M N : C} (e : M ≅ N) (ρ : R →+* End N) (r : R) :
    scalarEndConjugate e ρ r ≫ e.hom = e.hom ≫ ρ r := by
  change (e.hom ≫ ρ r ≫ e.inv) ≫ e.hom = e.hom ≫ ρ r
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem scalarEndConjugate_naturality {M N M' N' : C}
    (e : M ≅ M') (e' : N ≅ N') (ρ : R →+* End M') (σ : R →+* End N')
    (f : M ⟶ N) (f' : M' ⟶ N') (he : f ≫ e'.hom = e.hom ≫ f')
    (hr : ∀ r, ρ r ≫ f' = f' ≫ σ r) (r : R) :
    scalarEndConjugate e ρ r ≫ f = f ≫ scalarEndConjugate e' σ r := by
  apply (cancel_mono e'.hom).1
  calc
    (scalarEndConjugate e ρ r ≫ f) ≫ e'.hom = e.hom ≫ ρ r ≫ f' := by
      rw [Category.assoc, he, ← Category.assoc, scalarEndConjugate_hom, Category.assoc]
    _ = e.hom ≫ f' ≫ σ r := congrArg (fun k => e.hom ≫ k) (hr r)
    _ = (f ≫ scalarEndConjugate e' σ r) ≫ e'.hom := by
      rw [Category.assoc, scalarEndConjugate_hom]
      simpa only [Category.assoc] using (congrArg (fun k => k ≫ σ r) he).symm

/-- Apply coefficient endomorphisms through an additive functor. -/
def additiveFunctorScalarEnd (E : C ⥤ Ab.{w}) [E.Additive] (M : C)
    (ρ : R →+* End M) : R →+* AddMonoid.End (E.obj M) where
  toFun r := (E.map (ρ r)).hom
  map_one' := by
    ext x
    change E.map (ρ 1) x = x
    rw [map_one, End.one_def, E.map_id] <;> rfl
  map_mul' r s := by
    ext x
    change E.map (ρ (r * s)) x = E.map (ρ r) (E.map (ρ s) x)
    rw [map_mul, End.mul_def, E.map_comp] <;> rfl
  map_zero' := by
    ext x
    change E.map (ρ 0) x = 0
    rw [map_zero, E.map_zero] <;> rfl
  map_add' r s := by
    ext x
    change E.map (ρ (r + s)) x = E.map (ρ r) x + E.map (ρ s) x
    rw [map_add, E.map_add] <;> rfl

abbrev additiveFunctorScalarModule (E : C ⥤ Ab.{w}) [E.Additive] (M : C)
    (ρ : R →+* End M) : Module R (E.obj M) :=
  Module.compHom (E.obj M) (additiveFunctorScalarEnd E M ρ)

theorem additiveFunctorScalarModule_smul (E : C ⥤ Ab.{w}) [E.Additive] (M : C)
    (ρ : R →+* End M) (r : R) (x : E.obj M) :
    letI := additiveFunctorScalarModule E M ρ
    r • x = E.map (ρ r) x := rfl

/-- An intertwining coefficient map induces a linear cohomology map. -/
theorem additiveFunctorScalarModule_map_smul (E : C ⥤ Ab.{w}) [E.Additive]
    {M N : C} (ρ : R →+* End M) (σ : R →+* End N) (f : M ⟶ N)
    (hf : ∀ r, ρ r ≫ f = f ≫ σ r) (r : R) (x : E.obj M) :
    letI := additiveFunctorScalarModule E M ρ
    letI := additiveFunctorScalarModule E N σ
    E.map f (r • x) = r • E.map f x := by
  change E.map f (E.map (ρ r) x) = E.map (σ r) (E.map f x)
  exact ConcreteCategory.congr_hom
    ((E.map_comp (ρ r) f).symm.trans
      ((congrArg E.map (hf r)).trans (E.map_comp f (σ r)))) x

end Ladic
