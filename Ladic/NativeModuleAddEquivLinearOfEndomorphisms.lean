/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeModuleAddEquivLinear

/-! The independent target scalar action is retained when an additive
comparison intertwines its specified endomorphisms. -/
noncomputable section
namespace Ladic
open CategoryTheory
universe u v w
variable {R : Type u} [Ring R] (M : ModuleCat.{v} R)
  {N : Type w} [AddCommGroup N] [Module R N]

def nativeModuleAddEquivLinearOfEndomorphisms (e : M ≃+ N) (σ : R → N → N)
    (hσ : ∀ (a : R) (y : N), a • y = σ a y)
    (he : ∀ (a : R) (x : M), e (a • x) = σ a (e x)) : M ≃ₗ[R] N :=
  nativeModuleAddEquivLinear M e (fun a x => (he a x).trans (hσ a (e x)).symm)

end Ladic
