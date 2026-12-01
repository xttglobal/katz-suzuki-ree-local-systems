/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OffMarkedActualFiberDifferentSum

/-! A whole off-marked closed fiber contributes less than degree. Every such
fiber lying in the original differential branch image contributes at least
half the degree. These are bounds on ideal-sheaf coefficients. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry TopologicalSpace
open scoped Classical

theorem reeIntermediateClosedFiber_card_pos (n : ℕ) (b : gluedBaseScheme n)
    (hb : b ≠ genericPoint (gluedBaseScheme n))
    (hx : b ≠ reeQuotientCurve n (markedPoint n)) :
    0 < Nat.card (ReeIntermediateClosedFiber n b) := by
  obtain ⟨e, _, _, _, hf, _, _⟩ :=
    reeIntermediateCurve_offMarked_closed_fiber_profile n b hb hx
  letI : Finite (ReeIntermediateClosedFiber n b) := hf
  letI : Nonempty (ReeIntermediateClosedFiber n b) :=
    let ⟨y, hy⟩ := (reeIntermediateCurve n).surjective b
    ⟨⟨y, hy⟩⟩
  exact Nat.card_pos

theorem reeIntermediateCurve_offMarked_actual_fiber_sum_lt_degree (n : ℕ)
    (b : gluedBaseScheme n) (hb : b ≠ genericPoint (gluedBaseScheme n))
    (hx : b ≠ reeQuotientCurve n (markedPoint n)) :
    reeIntermediateActualFiberDifferentSum n b < ((q n ^ 3 + 1 : ℕ) : ℕ∞) := by
  rw [reeIntermediateCurve_offMarked_actual_fiber_different_sum n b hb hx]
  have h : q n ^ 3 + 1 - Nat.card (ReeIntermediateClosedFiber n b) < q n ^ 3 + 1 :=
    Nat.sub_lt (by omega) (reeIntermediateClosedFiber_card_pos n b hb hx)
  exact_mod_cast h

theorem reeIntermediateCurve_offMarked_actual_branch_half_degree (n : ℕ)
    (b : gluedBaseScheme n) (hb : b ≠ genericPoint (gluedBaseScheme n))
    (hx : b ≠ reeQuotientCurve n (markedPoint n))
    (hbranch : b ∈ reeIntermediateDifferentialBranchLocus n) :
    ((q n ^ 3 + 1 : ℕ) : ℕ∞) ≤ 2 * reeIntermediateActualFiberDifferentSum n b := by
  obtain ⟨e, he, _, _, _, hu, hdeg, hsum, _⟩ :=
    reeIntermediateCurve_offMarked_actual_fiber_different_profile n b hb hx
  obtain ⟨y, hlen, hy⟩ := hbranch
  let z : ReeIntermediateClosedFiber n b := ⟨y, hy⟩
  have hne : e ≠ 1 := by
    intro he1
    exact hlen ((reeIntermediateOffMarked_stalk_length_zero_iff_index_one n y
      (reeIntermediateClosedFiber_nonGeneric n b hb z) (hy.trans_ne hx)).mpr
        ((hu z).trans he1))
  have hi : e ≤ 2 * (e - 1) := by omega
  have hnat : q n ^ 3 + 1 ≤ 2 * (Nat.card (ReeIntermediateClosedFiber n b) * (e - 1)) := by
    calc
      q n ^ 3 + 1 = Nat.card (ReeIntermediateClosedFiber n b) * e := hdeg.symm
      _ ≤ Nat.card (ReeIntermediateClosedFiber n b) * (2 * (e - 1)) :=
        Nat.mul_le_mul_left _ hi
      _ = 2 * (Nat.card (ReeIntermediateClosedFiber n b) * (e - 1)) := by ring
  rw [hsum]
  exact_mod_cast hnat

end Ree.RationalEquationField
