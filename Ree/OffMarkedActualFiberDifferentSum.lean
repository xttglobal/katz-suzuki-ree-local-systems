/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OffMarkedActualSchemeUniformFiber
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Weighted different contributions are sums of the original global
different ideal-sheaf coefficients over whole original closed fibers. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped Classical BigOperators

def reeIntermediateActualFiberDifferentSum (n : ℕ) (b : gluedBaseScheme n) : ℕ∞ :=
  ∑' z : ReeIntermediateClosedFiber n b, reeIntermediateDifferentIdealSheafLength n z.val

theorem reeIntermediateClosedFiber_nonGeneric (n : ℕ) (b : gluedBaseScheme n)
    (hb : b ≠ genericPoint (gluedBaseScheme n)) (z : ReeIntermediateClosedFiber n b) :
    z.val ≠ genericPoint (gluedBaseScheme n) := fun he =>
  hb (z.property.symm.trans
    ((congrArg (reeIntermediateCurve n) he).trans (reeIntermediateCurve_genericPoint n)))

theorem reeIntermediateCurve_offMarked_actual_fiber_different_profile (n : ℕ)
    (b : gluedBaseScheme n) (hb : b ≠ genericPoint (gluedBaseScheme n))
    (hx : b ≠ reeQuotientCurve n (markedPoint n)) :
    ∃ e : ℕ, 0 < e ∧ e.Coprime 3 ∧ e ∣ q n ^ 3 + 1 ∧
      Finite (ReeIntermediateClosedFiber n b) ∧
      (∀ z : ReeIntermediateClosedFiber n b,
        Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) z.val = e) ∧
      Nat.card (ReeIntermediateClosedFiber n b) * e = q n ^ 3 + 1 ∧
      reeIntermediateActualFiberDifferentSum n b =
        ((Nat.card (ReeIntermediateClosedFiber n b) * (e - 1) : ℕ) : ℕ∞) ∧
      reeIntermediateActualFiberDifferentSum n b =
        ((q n ^ 3 + 1 - Nat.card (ReeIntermediateClosedFiber n b) : ℕ) : ℕ∞) := by
  obtain ⟨e, he, hc, hd, hf, hu, hdeg⟩ :=
    reeIntermediateCurve_offMarked_closed_fiber_profile n b hb hx
  letI : Finite (ReeIntermediateClosedFiber n b) := hf
  letI : Fintype (ReeIntermediateClosedFiber n b) := Fintype.ofFinite _
  have hlen : ∀ z : ReeIntermediateClosedFiber n b,
      reeIntermediateDifferentIdealSheafLength n z.val = ((e - 1 : ℕ) : ℕ∞) := fun z =>
    (reeIntermediateOffMarked_different_ideal_sheaf_length n z.val
      (reeIntermediateClosedFiber_nonGeneric n b hb z) (z.property.trans_ne hx)).trans
        (congrArg (fun i : ℕ => ((i - 1 : ℕ) : ℕ∞)) (hu z))
  have hsum : reeIntermediateActualFiberDifferentSum n b =
      ((Nat.card (ReeIntermediateClosedFiber n b) * (e - 1) : ℕ) : ℕ∞) := by
    rw [reeIntermediateActualFiberDifferentSum, tsum_fintype]
    simp only [hlen, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.cast_mul, Nat.card_eq_fintype_card]
  have hnat : Nat.card (ReeIntermediateClosedFiber n b) * (e - 1) =
      q n ^ 3 + 1 - Nat.card (ReeIntermediateClosedFiber n b) := by
    rw [Nat.mul_sub_left_distrib, mul_one, hdeg]
  exact ⟨e, he, hc, hd, hf, hu, hdeg, hsum,
    hsum.trans (congrArg (fun m : ℕ => (m : ℕ∞)) hnat)⟩

theorem reeIntermediateCurve_offMarked_actual_fiber_different_sum (n : ℕ)
    (b : gluedBaseScheme n) (hb : b ≠ genericPoint (gluedBaseScheme n))
    (hx : b ≠ reeQuotientCurve n (markedPoint n)) :
    reeIntermediateActualFiberDifferentSum n b =
      ((q n ^ 3 + 1 - Nat.card (ReeIntermediateClosedFiber n b) : ℕ) : ℕ∞) := by
  obtain ⟨e, _, _, _, _, _, _, _, hs⟩ :=
    reeIntermediateCurve_offMarked_actual_fiber_different_profile n b hb hx
  exact hs

end Ree.RationalEquationField
