/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public section
open CategoryTheory
universe u v w
namespace Ladic

/-- An additive functor carries an endomorphism equal to n times the
identity to multiplication by n. Both categories are kept abstract. -/
theorem additiveFunctor_map_eq_nsmul {C : Type u} [Category.{v} C] [Preadditive C]
    (F : C ⥤ Ab.{w}) [F.Additive] (M : C) (f : M ⟶ M)
    (n : ℕ) (hf : f = n • 𝟙 M) (x : F.obj M) : F.map f x = n • x := by
  rw [hf, CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id] <;> rfl

/-- An additive functor preserves annihilation by n. No exactness or
cohomological construction is involved in this abstract calculation. -/
theorem additiveFunctor_nsmul_of_nsmul_id {C : Type u} [Category.{v} C] [Preadditive C]
    (F : C ⥤ Ab.{w}) [F.Additive] (M : C) (n : ℕ)
    (hM : n • 𝟙 M = 0) (x : F.obj M) : n • x = 0 := by
  have h := additiveFunctor_map_eq_nsmul F M (0 : M ⟶ M) n hM.symm x
  rw [CategoryTheory.Functor.map_zero] at h
  exact h.symm

end Ladic
