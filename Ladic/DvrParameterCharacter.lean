/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Algebra.Group.Irreducible.Lemmas
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! The residue character of an inertia action on a uniformizer of a DVR.
It is the action on the one-dimensional cotangent space, constructed using
local ring automorphisms and their unit ratios. -/

@[expose] public noncomputable section
namespace Ladic
open IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

def parameterUnit (π : R) (hπ : Irreducible π) (σ : R ≃+* R) : Rˣ :=
  (IsDiscreteValuationRing.associated_of_irreducible R hπ
    ((MulEquiv.irreducible_iff σ.toMulEquiv).mpr hπ)).choose

theorem parameterUnit_spec (π : R) (hπ : Irreducible π) (σ : R ≃+* R) :
    π * (parameterUnit π hπ σ : R) = σ π :=
  (IsDiscreteValuationRing.associated_of_irreducible R hπ
    ((MulEquiv.irreducible_iff σ.toMulEquiv).mpr hπ)).choose_spec

theorem parameterUnit_one (π : R) (hπ : Irreducible π) :
    (parameterUnit π hπ 1 : R) = 1 := by
  apply mul_left_cancel₀ hπ.ne_zero
  exact (parameterUnit_spec π hπ 1).trans (mul_one π).symm

theorem parameterUnit_mul (π : R) (hπ : Irreducible π) (σ τ : R ≃+* R) :
    (parameterUnit π hπ (σ * τ) : R) =
      (parameterUnit π hπ σ : R) * σ (parameterUnit π hπ τ : R) := by
  apply mul_left_cancel₀ hπ.ne_zero
  rw [parameterUnit_spec, RingAut.mul_apply, ← parameterUnit_spec π hπ τ,
    map_mul, ← parameterUnit_spec π hπ σ, mul_assoc]

def dvrParameterCharacter {G : Type*} [Group G] (ρ : G →* RingAut R)
    (π : R) (hπ : Irreducible π)
    (hres : ∀ (g : G) (x : R), residue R (ρ g x) = residue R x) :
    G →* ResidueField R where
  toFun g := residue R (parameterUnit π hπ (ρ g) : R)
  map_one' := by rw [map_one, parameterUnit_one, map_one]
  map_mul' g h := by rw [map_mul, parameterUnit_mul, map_mul, hres]

theorem dvrParameterCharacter_ne_zero {G : Type*} [Group G] (ρ : G →* RingAut R)
    (π : R) (hπ : Irreducible π)
    (hres : ∀ (g : G) (x : R), residue R (ρ g x) = residue R x) (g : G) :
    dvrParameterCharacter ρ π hπ hres g ≠ 0 :=
  (residue_ne_zero_iff_isUnit _).mpr (parameterUnit π hπ (ρ g)).isUnit

end Ladic
