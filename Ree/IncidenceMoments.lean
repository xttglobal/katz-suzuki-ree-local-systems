/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CapPerpendicular

@[expose] public noncomputable section

/-! # First and second moments of finite incidence counts -/

namespace Ree

open scoped BigOperators Classical

noncomputable def incidenceRow {P I : Type*} [Fintype I] (R : P → I → Prop) (p : P) : ℤ :=
  ∑ i, if R p i then 1 else 0

theorem incidence_first_moment {P I : Type*} [Fintype P] [Fintype I]
    (R : P → I → Prop) (K : ℤ)
    (hK : ∀ i, (∑ p, if R p i then (1 : ℤ) else 0) = K) :
    (∑ p, incidenceRow R p) = (Fintype.card I : ℤ)*K := by
  unfold incidenceRow
  rw [Finset.sum_comm]
  simp only [hK,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem incidence_second_moment {P I : Type*} [Fintype P] [Fintype I]
    (R : P → I → Prop) (K μ : ℤ)
    (hK : ∀ i, (∑ p, if R p i then (1 : ℤ) else 0) = K)
    (hμ : ∀ i j, i ≠ j → (∑ p, if R p i ∧ R p j then (1 : ℤ) else 0) = μ) :
    (∑ p, (incidenceRow R p)^2) =
      (Fintype.card I : ℤ)*K+(Fintype.card I : ℤ)*((Fintype.card I : ℤ)-1)*μ := by
  have he (p : P) : (incidenceRow R p)^2 =
      ∑ i, ∑ j, if R p i ∧ R p j then (1 : ℤ) else 0 := by
    simp only [incidenceRow,pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : R p i <;> by_cases hj : R p j <;> simp [hi,hj]
  have hp (i j : I) : (∑ p, if R p i ∧ R p j then (1 : ℤ) else 0) =
      (if i = j then K-μ else 0)+μ := by
    by_cases hij : i = j
    · subst j
      simpa using hK i
    · simp [hij,hμ i j hij]
  simp_rw [he]
  rw [Finset.sum_comm]
  have hs (i : I) : (∑ p, ∑ j, if R p i ∧ R p j then (1 : ℤ) else 0) =
      K-μ+(Fintype.card I : ℤ)*μ := by
    rw [Finset.sum_comm]
    simp only [hp,Finset.sum_add_distrib]
    simp
  simp only [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem incidence_square_moment {P I : Type*} [Fintype P] [Fintype I]
    (R : P → I → Prop) (K μ m : ℤ)
    (hK : ∀ i, (∑ p, if R p i then (1 : ℤ) else 0) = K)
    (hμ : ∀ i j, i ≠ j → (∑ p, if R p i ∧ R p j then (1 : ℤ) else 0) = μ) :
    (∑ p, (incidenceRow R p-m)^2) =
      (Fintype.card I : ℤ)*K+(Fintype.card I : ℤ)*((Fintype.card I : ℤ)-1)*μ-
      2*m*((Fintype.card I : ℤ)*K)+(Fintype.card P : ℤ)*m^2 := by
  have he (p : P) : (incidenceRow R p-m)^2 =
      (incidenceRow R p)^2-2*m*incidenceRow R p+m^2 := by ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [incidence_first_moment R K hK,incidence_second_moment R K μ hK hμ]

end Ree
