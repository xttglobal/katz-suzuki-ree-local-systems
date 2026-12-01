/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Equiv.Basic

/-! A typed ModuleCat source keeps an additive equivalence and its proved
scalar law when constructing the linear equivalence. -/
noncomputable section
namespace Ladic
open CategoryTheory
universe u v w
variable {R : Type u} [Ring R] (M : ModuleCat.{v} R)
  {N : Type w} [AddCommGroup N] [Module R N]

def nativeModuleAddEquivLinear (e : M ≃+ N)
    (he : ∀ (a : R) (x : M), e (a • x) = a • e x) : M ≃ₗ[R] N :=
  { e with map_smul' := he }

end Ladic
