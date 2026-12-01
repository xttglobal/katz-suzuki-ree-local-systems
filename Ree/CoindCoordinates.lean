/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public noncomputable section

/-! # Coordinates for coinduced representations from a proved transversal

The equivalence is explicit evaluation on representatives.
-/

namespace Ree

open Representation

variable {k B G X V : Type*} [Semiring k] [Group B] [Group G]
  [AddCommMonoid V] [Module k V]
  (φ : B →* G) (σ : Representation k B V) (e : B × X ≃ G)
  (he : ∀ b x, e (b,x) = φ b * e (1,x))

include he in
theorem coindCoordinates_mul (b : B) (g : G) :
    e.symm (φ b * g) = (b * (e.symm g).1,(e.symm g).2) := by
  apply e.injective
  rw [Equiv.apply_symm_apply,he,map_mul,mul_assoc]
  have hh : φ (e.symm g).1 * e (1,(e.symm g).2) = g :=
    (he _ _).symm.trans (e.apply_symm_apply g)
  rw [hh]

noncomputable def coindCoordinates : coindV φ σ ≃ₗ[k] (X → V) where
  toFun f x := f.1 (e (1,x))
  invFun v := ⟨fun g => σ (e.symm g).1 (v (e.symm g).2),by
    intro b g
    change σ (e.symm (φ b * g)).1 (v (e.symm (φ b * g)).2) =
      σ b (σ (e.symm g).1 (v (e.symm g).2))
    rw [coindCoordinates_mul φ e he]
    simp only [map_mul,Module.End.mul_apply]⟩
  left_inv f := by
    apply Subtype.ext
    funext g
    change σ (e.symm g).1 (f.1 (e (1,(e.symm g).2))) = f.1 g
    rw [← f.2,← he,Prod.mk.eta,Equiv.apply_symm_apply]
  right_inv v := by
    funext x
    change σ (e.symm (e (1,x))).1 (v (e.symm (e (1,x))).2) = v x
    simp
  map_add' f g := rfl
  map_smul' c f := rfl

@[simp] theorem coindCoordinates_apply (f : coindV φ σ) (x : X) :
    coindCoordinates φ σ e he f x = f.1 (e (1,x)) := rfl

@[simp] theorem coindCoordinates_symm_apply (v : X → V) (g : G) :
    ((coindCoordinates φ σ e he).symm v).1 g = σ (e.symm g).1 (v (e.symm g).2) := rfl

end Ree
