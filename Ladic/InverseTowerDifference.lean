/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! The canonical product-difference sequence of an inverse tower. The
kernel is the categorical limit; no derived-limit comparison or
vanishing assertion is built into this construction. -/

@[expose] public noncomputable section
open CategoryTheory Limits Opposite
universe v u
namespace Ladic
section Preadditive
variable {C : Type u} [Category.{v} C] [Preadditive C]
  (F : ℕᵒᵖ ⥤ C) [HasProductsOfShape ℕ C]

/-- The endomorphism with n-th coordinate x_n - d_n(x_(n+1)). -/
def inverseTowerDifference :
    (∏ᶜ fun n : ℕ => F.obj (op n)) ⟶ ∏ᶜ fun n : ℕ => F.obj (op n) :=
  Pi.lift fun n => Pi.π _ n - Pi.π _ (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op

@[reassoc]
theorem inverseTowerDifference_π (n : ℕ) :
    inverseTowerDifference F ≫ Pi.π _ n =
      Pi.π _ n - Pi.π _ (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op :=
  Pi.lift_π _ n

/-- The map from any compatible cone to the product of its levels. -/
def inverseTowerConeInclusion (c : Cone F) :
    c.pt ⟶ ∏ᶜ fun n : ℕ => F.obj (op n) :=
  Pi.lift fun n => c.π.app (op n)

@[reassoc]
theorem inverseTowerConeInclusion_π (c : Cone F) (n : ℕ) :
    inverseTowerConeInclusion F c ≫ Pi.π _ n = c.π.app (op n) :=
  Pi.lift_π _ n

theorem inverseTowerConeInclusion_difference (c : Cone F) :
    inverseTowerConeInclusion F c ≫ inverseTowerDifference F = 0 := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, inverseTowerDifference_π, Preadditive.comp_sub,
    ← Category.assoc, inverseTowerConeInclusion_π, inverseTowerConeInclusion_π,
    c.w (homOfLE (Nat.le_succ n)).op, sub_self, zero_comp]

/-- A product section killed by the difference map is a compatible cone,
because the adjacent equations imply all naturality equations. -/
def inverseTowerConeOfDifferenceZero {T : C}
    (g : T ⟶ ∏ᶜ fun n : ℕ => F.obj (op n))
    (hg : g ≫ inverseTowerDifference F = 0) : Cone F where
  pt := T
  π := NatTrans.ofOpSequence (fun n => g ≫ Pi.π _ n) (by
    intro n
    change 𝟙 T ≫ (g ≫ Pi.π _ n) =
      (g ≫ Pi.π _ (n + 1)) ≫ F.map (homOfLE (Nat.le_succ n)).op
    rw [Category.id_comp]
    apply sub_eq_zero.mp
    have h := congrArg (fun k => k ≫ Pi.π (fun n : ℕ => F.obj (op n)) n) hg
    simpa only [Category.assoc, inverseTowerDifference_π,
      Preadditive.comp_sub, zero_comp] using h)

/-- The limit of the tower is the kernel of 1-shift. -/
def inverseTowerDifferenceKernel (c : Cone F) (hc : IsLimit c) :
    IsLimit (KernelFork.ofι (inverseTowerConeInclusion F c)
      (inverseTowerConeInclusion_difference F c)) :=
  KernelFork.IsLimit.ofι _ _
    (fun g hg => hc.lift (inverseTowerConeOfDifferenceZero F g hg))
    (fun g hg => by
      apply Pi.hom_ext
      intro n
      rw [Category.assoc, inverseTowerConeInclusion_π]
      exact hc.fac (inverseTowerConeOfDifferenceZero F g hg) (op n))
    (fun g hg m hm => by
      apply hc.hom_ext
      intro n
      have h := congrArg (fun k => k ≫ Pi.π (fun n : ℕ => F.obj (op n)) n.unop) hm
      calc
        m ≫ c.π.app n = g ≫ Pi.π _ n.unop := by
          simpa only [Category.assoc, inverseTowerConeInclusion_π] using h
        _ = hc.lift (inverseTowerConeOfDifferenceZero F g hg) ≫ c.π.app n :=
          (hc.fac (inverseTowerConeOfDifferenceZero F g hg) n).symm)

/-- The product-difference complex with a specified limiting point. -/
def inverseTowerDifferenceComplex (c : Cone F) : ShortComplex C :=
  ShortComplex.mk (inverseTowerConeInclusion F c) (inverseTowerDifference F)
    (inverseTowerConeInclusion_difference F c)

end Preadditive

variable {C : Type u} [Category.{v} C] [Abelian C]
  (F : ℕᵒᵖ ⥤ C) [HasProductsOfShape ℕ C]

/-- Exactness at the product, independent of any Mittag-Leffler hypothesis. -/
theorem inverseTowerDifferenceComplex_exact (c : Cone F) (hc : IsLimit c) :
    (inverseTowerDifferenceComplex F c).Exact :=
  (inverseTowerDifferenceComplex F c).exact_of_f_is_kernel
    (inverseTowerDifferenceKernel F c hc)

/-- Once the difference map is epic, the kernel statement supplies the
desired short exact sequence. -/
theorem inverseTowerDifferenceComplex_shortExact (c : Cone F) (hc : IsLimit c)
    [Epi (inverseTowerDifference F)] : (inverseTowerDifferenceComplex F c).ShortExact where
  exact := inverseTowerDifferenceComplex_exact F c hc
  mono_f := mono_of_isLimit_fork (inverseTowerDifferenceKernel F c hc)
  epi_g := show Epi (inverseTowerDifference F) from inferInstance

end Ladic
