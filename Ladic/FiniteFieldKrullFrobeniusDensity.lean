/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Ladic.ContinuousCharacterDenseGenerator

/-! The arithmetic Frobenius generates a dense cyclic subgroup of the Krull
Galois group of an algebraic normal extension of a finite field. Finite
normal restrictions and the Krull neighborhood basis discharge the density
claim. -/

@[expose] public noncomputable section
namespace Ladic
open scoped Topology
variable (k L : Type*) [Field k] [Fintype k] [Field L] [Algebra k L] [Normal k L]

theorem finiteFieldKrullFrobenius_zpowers_dense :
    Dense (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic k L) : Set Gal(L/k)) := by
  intro σ
  apply mem_closure_iff_nhds_one.mpr
  intro U hU
  obtain ⟨E, hfin, hnormal, hEU⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal k L U).mp hU
  letI : FiniteDimensional k E := hfin
  letI : Normal k E := hnormal
  letI : Finite E := Finite.of_injective (Module.finBasis k E).equivFun
    (Module.finBasis k E).equivFun.injective
  let r : Gal(L/k) →* Gal(E/k) := AlgEquiv.restrictNormalHom E
  have hr : r (FiniteField.frobeniusAlgEquivOfAlgebraic k L) =
      FiniteField.frobeniusAlgEquivOfAlgebraic k E := by
    ext x
    change ((AlgEquiv.restrictNormalHom E
      (FiniteField.frobeniusAlgEquivOfAlgebraic k L)) x : L) =
      ((FiniteField.frobeniusAlgEquivOfAlgebraic k E x : E) : L)
    rw [AlgEquiv.restrictNormalHom_apply]
    change (x : L) ^ Fintype.card k = ((x ^ Fintype.card k : E) : L)
    rfl
  obtain ⟨n, hn⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k E).surjective (r σ)
  change FiniteField.frobeniusAlgEquivOfAlgebraic k E ^ n.val = r σ at hn
  refine ⟨FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n.val,
    Subgroup.npow_mem_zpowers _ _, hEU ?_⟩
  rw [← E.restrictNormalHom_ker]
  change r (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n.val / σ) = 1
  rw [map_div, map_pow, hr, hn, div_eq_mul_inv, mul_inv_cancel]

theorem finiteFieldKrullCharacter_eq_one
    {A : Type*} [Group A] [TopologicalSpace A] [T2Space A]
    (χ : Gal(L/k) →* A) (hχ : Continuous χ)
    (hF : χ (FiniteField.frobeniusAlgEquivOfAlgebraic k L) = 1) :
    ∀ σ : Gal(L/k), χ σ = 1 :=
  continuousCharacter_eq_one_of_dense_generator χ hχ _
    (finiteFieldKrullFrobenius_zpowers_dense k L) hF

end Ladic
