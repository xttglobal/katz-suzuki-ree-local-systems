/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public noncomputable section

/-! # The determinant of coordinate translation

The determinant of copies of the regular action is the corresponding
permutation sign raised to the number of copies. A generator of a cyclic
group of even order has sign -1.
-/

namespace Ladic

open Equiv Representation

variable {H : Type} [CommGroup H]

def rightTranslation : H →* Perm H where
  toFun := Equiv.mulRight
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_comm, mul_left_comm]

variable [Fintype H]

noncomputable def regularSign : H →* ℤˣ := by
  classical
  exact Equiv.Perm.sign.comp rightTranslation

omit [Fintype H] in
theorem rightTranslation_isCycle (t : H) (ht : t ≠ 1)
    (hgen : ∀ u : H, u ∈ Subgroup.zpowers t) : (rightTranslation t).IsCycle := by
  refine ⟨1, ?_, ?_⟩
  · simpa [rightTranslation] using ht
  · intro u _
    obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp (hgen u)
    refine ⟨m, ?_⟩
    rw [← map_zpow]
    simpa [rightTranslation] using hm

theorem regularSign_generator (t : H) (ht : t ≠ 1)
    (hgen : ∀ u : H, u ∈ Subgroup.zpowers t) (heven : Even (Fintype.card H)) :
    regularSign t = -1 := by
  classical
  have hcycle := rightTranslation_isCycle t ht hgen
  have hs : (rightTranslation t).support = Finset.univ := by
    ext u
    simp [Equiv.Perm.mem_support, rightTranslation, ht]
  change Equiv.Perm.sign (rightTranslation t) = -1
  rw [hcycle.sign, hs, Finset.card_univ, heven.neg_one_pow]

/-- An even cyclic group has a unique nontrivial sign character. -/
theorem regularSign_eq_of_nontrivial [IsCyclic H] (heven : Even (Fintype.card H))
    (χ : H →* ℤˣ) (hnt : ∃ u, χ u ≠ 1) : regularSign = χ := by
  obtain ⟨t,ht⟩ := IsCyclic.exists_generator (α := H)
  have hχ : χ t ≠ 1 := by
    intro h
    obtain ⟨u,hu⟩ := hnt
    obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp (ht u)
    exact hu (by simp [h])
  have ht1 : t ≠ 1 := fun h => hχ (by simp [h])
  have hsign := regularSign_generator t ht1 ht heven
  have hχneg : χ t = -1 := (Int.units_eq_one_or (χ t)).resolve_left hχ
  ext u
  obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp (ht u)
  simp only [map_zpow, hsign, hχneg]

variable {K I : Type} [Field K] [Fintype I]
  (ρ : Representation K H (H × I → K))
  (hρ : ∀ t f u i, ρ t f (u,i) = f (u*t,i))

include hρ in
theorem det_regular_copies (t : H) :
    LinearMap.det (ρ t) = ((regularSign t : ℤ) : K) ^ Fintype.card I := by
  classical
  let σ : Perm (H × I) := Equiv.prodCongrLeft (fun _ : I => Equiv.mulRight t)
  have hmat : LinearMap.toMatrix (Pi.basisFun K (H × I)) (Pi.basisFun K (H × I)) (ρ t) =
      σ.permMatrix K := by
    apply Matrix.ext
    rintro ⟨u,i⟩ ⟨v,j⟩
    simp [hρ, Equiv.Perm.permMatrix, σ,
      Equiv.prodCongrLeft, PEquiv.toMatrix_apply, Pi.single_apply, eq_comm]
  rw [← LinearMap.det_toMatrix (Pi.basisFun K (H × I)), hmat, Matrix.det_permutation]
  dsimp [σ]
  rw [Equiv.Perm.sign_prodCongrLeft]
  simp [regularSign, rightTranslation]

end Ladic
