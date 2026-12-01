/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatCoordinates
public import Ree.CoindCoordinates
public import Ree.MatrixFaithful
public import Ree.BorelQuadraticLine
public import Mathlib.RepresentationTheory.Invariants

@[expose] public noncomputable section

/-! # The quadratic Borel character coinduced to the concrete Ree matrix group

This constructs a full-group representation of degree q³+1. It does not
construct its degree-D constituent or assume a character-sum identity.
-/

namespace Ree

open Representation Module
open scoped Classical

variable (n : ℕ) {E : Type} [Field E] [Fintype (ReeField n)]

noncomputable abbrev QuadraticCoindV := coindV (matrixGroupBorel n) (borelQuadraticLine (E := E) n)

noncomputable def quadraticCoind : Representation E (ReeMatrixGroup n) (QuadraticCoindV (E := E) n) :=
  coind (matrixGroupBorel n) (borelQuadraticLine (E := E) n)

noncomputable def quadraticCoindCoordinates :
    QuadraticCoindV (E := E) n ≃ₗ[E] (MatrixCosetIndex n → E) :=
  coindCoordinates (matrixGroupBorel n) (borelQuadraticLine n) (matrixLeftBruhatEquiv n)
    (by intro b x; simp only [matrixLeftBruhatEquiv_apply,map_one,one_mul])

noncomputable instance : Module.Finite E (QuadraticCoindV (E := E) n) := by
  letI := Fintype.ofFinite (MatrixCosetIndex n)
  exact Module.Finite.of_surjective (quadraticCoindCoordinates (E := E) n).symm.toLinearMap
    (quadraticCoindCoordinates (E := E) n).symm.surjective

theorem quadraticCoind_finrank : finrank E (QuadraticCoindV (E := E) n) = q n^3+1 := by
  letI := Fintype.ofFinite (MatrixCosetIndex n)
  rw [(quadraticCoindCoordinates (E := E) n).finrank_eq,Module.finrank_pi,
    ← Nat.card_eq_fintype_card,matrixCosetIndex_card]

@[simp] theorem quadraticCoind_apply (g : ReeMatrixGroup n)
    (f : QuadraticCoindV (E := E) n) (x : ReeMatrixGroup n) :
    (quadraticCoind n g f).1 x = f.1 (x*g) := rfl

@[simp] theorem quadraticCoindCoordinates_none (f : QuadraticCoindV (E := E) n) :
    quadraticCoindCoordinates n f none = f.1 1 := by
  change f.1 (matrixLeftBruhatEquiv n (1,none)) = f.1 1
  simp [matrixCosetRep]

variable [CharZero E]

theorem quadraticCoind_invariants : (quadraticCoind (E := E) n).invariants = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  have hc : ∀ x : ReeMatrixGroup n, f.1 x = f.1 1 := by
    intro x
    have hh := congrArg (fun v : QuadraticCoindV (E := E) n => v.1 1) (hf x)
    simpa only [quadraticCoind_apply,one_mul] using hh
  obtain ⟨t,ht⟩ := quadraticChar_exists_neg_one' (F := ReeField n)
    (by rw [ringChar.eq (ReeField n) 3]; norm_num)
  have hh := f.2 (borelTame n t) 1
  rw [mul_one,hc,borelQuadraticLine_apply] at hh
  change f.1 1 = (quadraticChar (ReeField n) (t : ReeField n) : E) * f.1 1 at hh
  rw [ht] at hh
  have hz : f.1 1 = 0 := by
    norm_num at hh
    linear_combination (1/2 : E) * hh
  change f = 0
  apply Subtype.ext
  funext x
  exact (hc x).trans hz

theorem quadraticCoind_nontrivial : ∃ g, quadraticCoind (E := E) n g ≠ 1 := by
  by_contra hh
  push Not at hh
  let f := (quadraticCoindCoordinates (E := E) n).symm (fun _ => 1)
  have hf : f ∈ (quadraticCoind n).invariants := by
    intro g
    rw [hh g]
    rfl
  rw [quadraticCoind_invariants] at hf
  have hz : f = 0 := hf
  have he := congrArg (fun v => quadraticCoindCoordinates (E := E) n v none) hz
  have he' : (1 : E) = 0 := by
    simpa only [f,LinearEquiv.apply_symm_apply,map_zero,Pi.zero_apply] using he
  exact one_ne_zero he'

theorem quadraticCoind_injective (hn : 1 ≤ n) :
    Function.Injective (quadraticCoind (E := E) n) := by
  obtain ⟨g,hg⟩ := quadraticCoind_nontrivial (E := E) n
  exact matrixGroup_representation_injective n hn _ hg

end Ree
