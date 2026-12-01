/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RepresentationTheory.Basic

@[expose] public noncomputable section

/-! # An explicit representation of a semidirect product

Given a representation of N on functions on I, extend its space to functions
on H × I. At (u,i), the N-action is twisted by u and H translates u on the
right. The semidirect multiplication proves the representation law directly.
-/

namespace Ladic

variable {K N H I : Type} [Field K] [Group N] [Group H]
  (φ : H →* MulAut N) (ρ : Representation K N (I → K))

def semidirectOperator (g : N ⋊[φ] H) : (H × I → K) →ₗ[K] (H × I → K) where
  toFun f z := ρ (φ z.1 g.left) (fun i => f (z.1 * g.right, i)) z.2
  map_add' f f' := by
    funext z
    change ρ _ ((fun i => f (_, i)) + (fun i => f' (_, i))) _ = _
    rw [map_add]
    rfl
  map_smul' c f := by
    funext z
    change ρ _ (c • (fun i => f (_, i))) _ = _
    rw [map_smul]
    rfl

def semidirectRepresentation : Representation K (N ⋊[φ] H) (H × I → K) where
  toFun := semidirectOperator φ ρ
  map_one' := by
    apply LinearMap.ext
    intro f
    funext z
    simp [semidirectOperator]
  map_mul' g g' := by
    apply LinearMap.ext
    intro f
    funext z
    simp [semidirectOperator, map_mul, mul_assoc]

@[simp] theorem semidirectRepresentation_apply (g : N ⋊[φ] H) (f : H × I → K)
    (u : H) (i : I) :
    semidirectRepresentation φ ρ g f (u,i) =
      ρ (φ u g.left) (fun j => f (u * g.right,j)) i := rfl

@[simp] theorem semidirectRepresentation_inr (t u : H) (i : I) (f : H × I → K) :
    semidirectRepresentation φ ρ (SemidirectProduct.inr t) f (u,i) = f (u*t,i) := by
  simp

@[simp] theorem semidirectRepresentation_inl (g : N) (u : H) (i : I)
    (f : H × I → K) :
    semidirectRepresentation φ ρ (SemidirectProduct.inl g) f (u,i) =
      ρ (φ u g) (fun j => f (u,j)) i := by
  simp

end Ladic
