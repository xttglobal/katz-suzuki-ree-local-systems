/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.InverseTowerDifference
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-! Recursive lifting solves 1-shift for a surjective inverse system of
abelian groups. This is the elementary surjective-tower Mittag-Leffler input. -/

@[expose] public noncomputable section
open CategoryTheory Limits Opposite
universe u
namespace Ladic

/-- Recursively lift the discrepancy at each level. No additive splitting
of the transition maps is required. -/
def inverseTowerDifferenceSolution
    (A : ℕ → Type u) [∀ n, AddCommGroup (A n)]
    (d : ∀ n, A (n + 1) → A n) (hd : ∀ n, Function.Surjective (d n))
    (b : ∀ n, A n) : ∀ n, A n
  | 0 => 0
  | n + 1 => (hd n (inverseTowerDifferenceSolution A d hd b n - b n)).choose

theorem inverseTowerDifferenceSolution_spec
    (A : ℕ → Type u) [∀ n, AddCommGroup (A n)]
    (d : ∀ n, A (n + 1) → A n) (hd : ∀ n, Function.Surjective (d n))
    (b : ∀ n, A n) (n : ℕ) :
    inverseTowerDifferenceSolution A d hd b n -
        d n (inverseTowerDifferenceSolution A d hd b (n + 1)) = b n := by
  change inverseTowerDifferenceSolution A d hd b n -
    d n ((hd n (inverseTowerDifferenceSolution A d hd b n - b n)).choose) = b n
  rw [(hd n (inverseTowerDifferenceSolution A d hd b n - b n)).choose_spec]
  exact sub_sub_cancel _ _

/-- The categorical product-difference map is surjective when all
adjacent group transition maps are surjective. -/
theorem inverseTowerDifferenceAb_surjective (F : ℕᵒᵖ ⥤ Ab.{u})
    (hF : ∀ n, Function.Surjective (F.map (homOfLE (Nat.le_succ n)).op)) :
    Function.Surjective (inverseTowerDifference F) := by
  intro b
  let A : ℕ → Ab.{u} := fun n => F.obj (op n)
  let e : (∏ᶜ A) ≅ AddCommGrpCat.of (∀ n, A n) :=
    (limit.isLimit (Discrete.functor A)).conePointUniqueUpToIso
      (AddCommGrpCat.HasLimit.productLimitCone A).isLimit
  have he (x : ∀ n, A n) (n : ℕ) : Pi.π A n (e.inv x) = x n :=
    ConcreteCategory.congr_hom
      ((limit.isLimit (Discrete.functor A)).conePointUniqueUpToIso_inv_comp
        (AddCommGrpCat.HasLimit.productLimitCone A).isLimit (Discrete.mk n)) x
  let x : ∀ n, A n := inverseTowerDifferenceSolution (fun n => A n)
    (fun n => F.map (homOfLE (Nat.le_succ n)).op) hF (fun n => Pi.π A n b)
  refine ⟨e.inv x, ?_⟩
  apply Concrete.limit_ext (Discrete.functor A)
  intro n
  change Pi.π A n.as (inverseTowerDifference F (e.inv x)) = Pi.π A n.as b
  rw [← ConcreteCategory.comp_apply, inverseTowerDifference_π]
  change Pi.π A n.as (e.inv x) -
    F.map (homOfLE (Nat.le_succ n.as)).op (Pi.π A (n.as + 1) (e.inv x)) = _
  rw [he, he]
  exact inverseTowerDifferenceSolution_spec (fun n => A n)
    (fun n => F.map (homOfLE (Nat.le_succ n)).op) hF
    (fun n => Pi.π A n b) n.as

/-- Surjective systems of abelian groups have an epic difference map. -/
theorem inverseTowerDifferenceAb_epi (F : ℕᵒᵖ ⥤ Ab.{u})
    [∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op)] :
    Epi (inverseTowerDifference F) :=
  (AddCommGrpCat.epi_iff_surjective _).mpr
    (inverseTowerDifferenceAb_surjective F
      (fun n => (AddCommGrpCat.epi_iff_surjective _).mp inferInstance))

end Ladic
