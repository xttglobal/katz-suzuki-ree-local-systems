/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.HeckeProjector
public import Ree.MatrixFaithful
public import Mathlib.RepresentationTheory.Subrepresentation

@[expose] public noncomputable section

/-! # The degree-D constituent of the quadratic coinduced representation -/

namespace Ree

open Representation Module

variable (n : ℕ) {E : Type} [Field E] [CharZero E] [Fintype (ReeField n)]

omit [CharZero E] in
theorem quadraticHeckeProjector_intertwines (g : ReeMatrixGroup n) (x : QuadraticCoindV (E := E) n) :
    quadraticHeckeProjector n (quadraticCoind n g x) = quadraticCoind n g (quadraticHeckeProjector n x) := by
  have ht := Representation.IntertwiningMap.isIntertwining (quadraticCoind (E := E) n)
    (quadraticCoind (E := E) n) (quadraticHecke (E := E) n) g x
  change quadraticHeckeLinear n (quadraticCoind n g x) = quadraticCoind n g (quadraticHeckeLinear n x) at ht
  simp only [quadraticHeckeProjector,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,
    map_smul,map_sub,ht]

noncomputable def degreeDConstituent : Subrepresentation (quadraticCoind (E := E) n) where
  toSubmodule := LinearMap.range (quadraticHeckeProjector n)
  apply_mem_toSubmodule g := by
    rintro x ⟨y,rfl⟩
    exact ⟨quadraticCoind n g y,quadraticHeckeProjector_intertwines n g y⟩

noncomputable abbrev DegreeDConstituentV := (degreeDConstituent (E := E) n).toSubmodule

noncomputable def degreeDRepresentation : Representation E (ReeMatrixGroup n) (DegreeDConstituentV (E := E) n) :=
  (degreeDConstituent n).toRepresentation

theorem degreeDConstituent_finrank : finrank E (DegreeDConstituentV (E := E) n) = D n :=
  quadraticHeckeProjector_range_finrank n

theorem degreeDRepresentation_invariants : Representation.invariants (k := E) (V := DegreeDConstituentV (E := E) n) (degreeDRepresentation n) = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have hi : x.1 ∈ (quadraticCoind (E := E) n).invariants := by
    intro g
    exact congrArg Subtype.val (hx g)
  rw [quadraticCoind_invariants] at hi
  exact Subtype.ext hi

theorem degreeDRepresentation_nontrivial : ∃ g, degreeDRepresentation (E := E) n g ≠ 1 := by
  by_contra hh
  push Not at hh
  have hz : ∀ x : DegreeDConstituentV (E := E) n, x = 0 := by
    intro x
    have hi : x ∈ (degreeDRepresentation n).invariants := by intro g; rw [hh g]; rfl
    rw [degreeDRepresentation_invariants] at hi
    exact hi
  letI : Subsingleton (DegreeDConstituentV (E := E) n) := ⟨fun x y => (hz x).trans (hz y).symm⟩
  have hd := degreeDConstituent_finrank (E := E) n
  rw [finrank_zero_of_subsingleton] at hd
  have hq := q_pos n
  have hD : 0 < D n := by
    unfold D
    have hs : q n ≤ q n^2 := by nlinarith
    omega
  omega

theorem degreeDRepresentation_injective (hn : 1 ≤ n) :
    Function.Injective (degreeDRepresentation (E := E) n) := by
  obtain ⟨g,hg⟩ := degreeDRepresentation_nontrivial (E := E) n
  exact matrixGroup_representation_injective n hn
    (E := E) (V := DegreeDConstituentV (E := E) n) (degreeDRepresentation n) hg

/- Irreducibility is a separate remaining integration step. -/

end Ree
