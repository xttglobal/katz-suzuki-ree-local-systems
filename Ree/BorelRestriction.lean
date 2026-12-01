/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BorelSplitting
public import Ladic.SimpleDeterminant

@[expose] public noncomputable section

/-! # Restriction from a simple group containing the concrete Borel group

This proves the finite-group implication used in the Ree comparison. The
ambient group, its simplicity, a faithful degree-D representation, and an
embedding of the concrete Borel group remain explicit inputs.
-/

namespace Ree

open Representation ThreeGroup Module
open scoped Classical

variable (n : ℕ)

/-- Two explicit wild elements do not commute. -/
theorem borel_noncommutative : ∃ a b : BorelGroup n, a*b ≠ b*a := by
  let a : ThreeGroup n (ReeField n) := ⟨1,0,0⟩
  let b : ThreeGroup n (ReeField n) := ⟨0,1,0⟩
  refine ⟨borelWild n a, borelWild n b, ?_⟩
  intro heq
  have hp : a*b = b*a := by
    apply SemidirectProduct.inl_injective (φ := tameAction n)
    change borelWild n (a*b) = borelWild n (b*a)
    simpa only [map_mul] using heq
  have hc := congrArg ThreeGroup.C hp
  have h2 : (2 : ReeField n) ≠ 0 := by
    rw [two_eq_neg_one]
    exact neg_ne_zero.mpr one_ne_zero
  apply h2
  simpa [a,b,zero_pow_h,zero_pow_two_h] using hc

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

/-- A faithful action cannot kill the explicit nonidentity central translation. -/
theorem borel_central_action_of_faithful (τ : Representation E (BorelGroup n) V)
    (hτ : Function.Injective τ) :
    ∃ c v, τ (borelWild n (central c)) v ≠ v := by
  have hz : borelWild n (central (1 : ReeField n)) ≠ 1 := by
    intro hh
    have hc := congrArg (fun z : BorelGroup n => z.left.C) hh
    exact one_ne_zero hc
  refine ⟨1, ?_⟩
  by_contra! hh
  apply hz
  apply hτ
  rw [map_one]
  apply LinearMap.ext
  intro v
  exact hh v

variable [CharZero E] [FiniteDimensional E V] [Fintype (ReeField n)]
  {H : Type} [Group H] [IsSimpleGroup H]
  (ι : BorelGroup n →* H) (hι : Function.Injective ι)
  (ρ : Representation E H V) (hρ : Function.Injective ρ)
  (ψ : AddChar (ReeField n) E) (hψ : ψ.IsPrimitive)

include hι hρ hψ in
/-- Simplicity and faithfulness supply determinant one and nontrivial centre;
the splitting and its quadratic line are conclusions. -/
theorem borel_restriction_of_simple (hn : 1 ≤ n) (hdim : finrank E V = D n) :
    Nonempty (((borelQuadraticLine (E := E) n).prod (borelRepresentation n ψ)).Equiv
      (ρ.comp ι)) := by
  have hnc : ∃ a b : H, a*b ≠ b*a := by
    obtain ⟨a,b,hab⟩ := borel_noncommutative n
    refine ⟨ι a,ι b,fun hh => hab (hι ?_)⟩
    simpa only [map_mul] using hh
  exact borel_equiv_quadratic_prod n ψ hψ (ρ.comp ι) hn hdim
    (borel_central_action_of_faithful n (ρ.comp ι) (hρ.comp hι))
    (fun g => Ladic.simple_representation_det ρ hnc (ι g))

end Ree
