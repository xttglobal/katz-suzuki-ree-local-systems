/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymCompactCoverChart
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.Galois.Basic

/-! The finite projective Prym map is generically separable, with
Galois group of order two. Its separability uses characteristic three. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open Module Polynomial Ladic
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {k : Type} [Field k] [CharP k 3] (f : k[X])
local notation "Q" => RatFunc k
local notation "big" => f.comp (X^2)
local notation "F" => prymCubicField f
local notation "G" => prymCubicField big

private theorem quadraticGalois_three {A B : Type*} [Field A] [CharP A 3] [Field B] [Algebra A B]
    (degree : finrank A B = 2) : IsGalois A B ∧ Nat.card (B ≃ₐ[A] B) = 2 := by
  letI := Module.finite_of_finrank_pos (R := A) (M := B) (by omega)
  letI : Algebra.IsQuadraticExtension A B := ⟨degree⟩
  have div : Field.finInsepDegree A B ∣ 2 :=
    ⟨Field.finSepDegree A B, by rw [Nat.mul_comm,Field.finSepDegree_mul_finInsepDegree,degree]⟩
  obtain ⟨m,hm⟩ := finInsepDegree_eq_pow A B 3
  have one : Field.finInsepDegree A B = 1 := by
    cases m with
    | zero => simpa using hm
    | succ m =>
      have dvd : 3 ∣ Field.finInsepDegree A B := by rw [hm,pow_succ]; exact Nat.dvd_mul_left _ _
      exact False.elim ((by decide : ¬3 ∣ 2) (dvd.trans div))
  letI : Algebra.IsSeparable A B := (isSeparable_iff_finInsepDegree_eq_one A B).mpr one
  exact ⟨inferInstance, (IsGalois.card_aut_eq_finrank A B).trans degree⟩

abbrev cubicFunctionFieldStructure (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) : Field F := by
  letI : Fact (Irreducible (primeASPolynomial 3 (algebraMap k[X] Q f))) :=
    ⟨cubicPrimeToDegree_generic_irreducible f pos prime⟩
  exact AdjoinRoot.instField

theorem prymSquareField_galois (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree)
    (pos₂ : 0 < (big).natDegree) (prime₂ : ¬3 ∣ (big).natDegree) :
    letI := cubicFunctionFieldStructure f pos prime
    letI := cubicFunctionFieldStructure big pos₂ prime₂
    letI := (prymSquareFieldMap k f).toAlgebra
    IsGalois F G ∧ Nat.card (G ≃ₐ[F] G) = 2 := by
  letI := cubicFunctionFieldStructure f pos prime
  letI := cubicFunctionFieldStructure big pos₂ prime₂
  letI := (prymSquareFieldMap k f).toAlgebra
  letI : CharP F 3 := charP_of_injective_ringHom (f := algebraMap Q F) (algebraMap Q F).injective 3
  exact quadraticGalois_three (prymSquareField_degree f pos prime)

end Ree.DefiningField.PrymModel
