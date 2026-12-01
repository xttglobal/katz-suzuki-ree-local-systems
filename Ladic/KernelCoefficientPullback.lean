/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! The canonical map from the image of a kernel, and its compatibility
with morphisms characterized by their kernel inclusions. -/

@[expose] public noncomputable section
universe u v u' v'
namespace Ladic
open CategoryTheory CategoryTheory.Limits
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasKernels D]
  (F : C ⥤ D) [F.Additive]

/-- A coefficient square induces a canonical map on kernels. -/
def kernelCoefficientPullback {A : C} {B : D} (p : A ⟶ A) (q : B ⟶ B)
    (c : F.obj A ⟶ B) (h : F.map p ≫ c = c ≫ q) :
    F.obj (kernel p) ⟶ kernel q :=
  kernel.lift q (F.map (kernel.ι p) ≫ c) (by
    rw [Category.assoc, ← h, ← Category.assoc, ← F.map_comp,
      kernel.condition, Functor.map_zero, zero_comp])

@[reassoc]
theorem kernelCoefficientPullback_ι {A : C} {B : D} (p : A ⟶ A) (q : B ⟶ B)
    (c : F.obj A ⟶ B) (h : F.map p ≫ c = c ≫ q) :
    kernelCoefficientPullback F p q c h ≫ kernel.ι q = F.map (kernel.ι p) ≫ c :=
  kernel.lift_ι _ _ _

/-- Kernel maps commute with transitions whose inclusions are specified
by endomorphisms of the ambient objects. -/
theorem kernelCoefficientPullback_transition {A : C} {B : D}
    (p₀ p₁ : A ⟶ A) (q₀ q₁ : B ⟶ B) (c : F.obj A ⟶ B)
    (h₀ : F.map p₀ ≫ c = c ≫ q₀) (h₁ : F.map p₁ ≫ c = c ≫ q₁)
    (s : kernel p₁ ⟶ kernel p₀) (t : kernel q₁ ⟶ kernel q₀)
    (a : A ⟶ A) (b : B ⟶ B)
    (hs : s ≫ kernel.ι p₀ = kernel.ι p₁ ≫ a)
    (ht : t ≫ kernel.ι q₀ = kernel.ι q₁ ≫ b)
    (hab : F.map a ≫ c = c ≫ b) :
    F.map s ≫ kernelCoefficientPullback F p₀ q₀ c h₀ =
      kernelCoefficientPullback F p₁ q₁ c h₁ ≫ t := by
  apply (cancel_mono (kernel.ι q₀)).mp
  simp only [Category.assoc, kernelCoefficientPullback_ι, ht]
  rw [← Category.assoc (F.map s), ← F.map_comp, hs, F.map_comp,
    Category.assoc, hab, ← Category.assoc,
    ← kernelCoefficientPullback_ι F p₁ q₁ c h₁, Category.assoc]

end Ladic
