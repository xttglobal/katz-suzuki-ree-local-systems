/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateRationalDifferential
public import Ladic.RationalInfinityDifferential

/-! The exact degree 2q³ of the differential numerator, including its
valuation-derived contribution at infinity. This is a rational
differential calculation. The comparison with the scheme cover's
different divisor, and hence the branch theorem, remain separate. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open scoped Classical

theorem reeIntermediateCoordinate_chart_cover (n : ℕ) (c : LaurentTower.Constants n) :
    (reeIntermediateCoordinate n).num.eval c ≠ 0 ∨
      (reeIntermediateCoordinate n).denom.eval c ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨u, v, huv⟩ := (reeIntermediateCoordinate n).isCoprime_num_denom
  have he := congrArg (Polynomial.eval c) huv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, h.1, h.2,
    mul_zero, add_zero, Polynomial.eval_one] at he
  exact zero_ne_one he

def reeIntermediateInfinityOrder (n : ℕ) : ℕ :=
  2*q n^3 - (reeIntermediateWronskian n).natDegree

theorem reeIntermediateInfinityJacobian_valuation (n : ℕ) :
    RatFunc.inftyValuation (LaurentTower.Constants n)
      (Ladic.rationalInfinityJacobian (reeIntermediateCoordinate n)) =
        WithZero.exp (-(reeIntermediateInfinityOrder n : ℤ)) := by
  have hf : reeIntermediateCoordinate n ≠ 0 := by
    intro he
    exact reeIntermediateCoordinate_nonconstant n ⟨0, he.trans (map_zero RatFunc.C).symm⟩
  rw [Ladic.rationalInfinityJacobian_valuation _ hf (reeIntermediateWronskian_ne_zero n),
    reeIntermediateCoordinate_degree]
  congr 1
  change ((reeIntermediateWronskian n).natDegree : ℤ) + 2 - 2*(q n^3+1 : ℕ) = _
  rw [reeIntermediateInfinityOrder, Nat.cast_sub (reeIntermediateWronskian_degree_le n)]
  push_cast
  ring

theorem reeIntermediateDifferential_total_degree (n : ℕ) :
    (reeIntermediateWronskian n).roots.card + reeIntermediateInfinityOrder n = 2*q n^3 := by
  have hs := IsAlgClosed.splits (reeIntermediateWronskian n)
  rw [← hs.natDegree_eq_card_roots]
  exact Nat.add_sub_of_le (reeIntermediateWronskian_degree_le n)

end Ree.RationalEquationField
