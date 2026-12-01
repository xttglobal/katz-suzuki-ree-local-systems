/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OffMarkedActualFiberDifferentSum
public import Ree.MarkedIntermediateGlobalFiber
public import Ree.IntermediateWildDifferentExponent
public import Ree.MarkedQuotientSchemeDifferentLength

/-! Sum the entire original marked quotient fiber. Its two distinct
source points have coefficients zero and the proved wild exponent. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Classical BigOperators

theorem reeMarkedIntermediate_different_ideal_sheaf_length_zero (n : ℕ) :
    reeIntermediateDifferentIdealSheafLength n (gluedCoverMap n (markedPoint n)) = 0 :=
  (reeIntermediateDifferentIdealSheafLength_eq_native n _).trans
    ((reeIntermediateNativeDifferentLength_eq_stalk n _).trans
      (reeMarkedIntermediate_scheme_differential_length_zero n))

theorem intermediateWildDifferentExponent_pos (n : ℕ) :
    0 < intermediateWildDifferentExponent n := by
  have hq := pow_pos (q_pos n) 3
  unfold intermediateWildDifferentExponent
  omega

theorem reeMarkedIntermediate_actual_fiber_different_sum (n : ℕ) :
    reeIntermediateActualFiberDifferentSum n (reeQuotientCurve n (markedPoint n)) =
      (intermediateWildDifferentExponent n : ℕ∞) := by
  let a : ReeMarkedIntermediateFiber n := ⟨gluedCoverMap n (markedPoint n),
    (congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f (markedPoint n))
      (reeIntermediateCurve_factor n))⟩
  let x := (matrixCurveAction n (matrixGroupWeyl n)⁻¹).hom (markedPoint n)
  let b : ReeMarkedIntermediateFiber n := ⟨gluedCoverMap n x,
    ((congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f x)
      (reeIntermediateCurve_factor n))).trans
        (reeQuotientCurve_marked_orbit n (matrixGroupWeyl n)⁻¹)⟩
  have ha : reeIntermediateDifferentIdealSheafLength n a.val = 0 :=
    reeMarkedIntermediate_different_ideal_sheaf_length_zero n
  have hb : reeIntermediateDifferentIdealSheafLength n b.val =
      (intermediateWildDifferentExponent n : ℕ∞) :=
    (reeIntermediateDifferentIdealSheafLength_eq_native n _).trans
      ((reeIntermediateNativeDifferentLength_eq_stalk n _).trans
        (reeMarkedWeyl_intermediate_scheme_different_length n))
  have hab : a ≠ b := by
    intro he
    have hz : (intermediateWildDifferentExponent n : ℕ∞) = 0 :=
      hb.symm.trans ((congrArg (fun z : ReeMarkedIntermediateFiber n =>
        reeIntermediateDifferentIdealSheafLength n z.val) he).symm.trans ha)
    exact (intermediateWildDifferentExponent_pos n).ne' (Nat.cast_injective hz)
  letI : Finite (ReeMarkedIntermediateFiber n) :=
    Finite.of_injective (reeMarkedIntermediateFiberBoolEquiv n) (reeMarkedIntermediateFiberBoolEquiv n).injective
  letI : Fintype (ReeMarkedIntermediateFiber n) := Fintype.ofFinite _
  have hpair : ({a, b} : Finset (ReeMarkedIntermediateFiber n)) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (by simp) (by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, reeMarkedIntermediateFiber_card]
      simp [hab])
  change (∑' z : ReeMarkedIntermediateFiber n, reeIntermediateDifferentIdealSheafLength n z.val) = _
  rw [tsum_fintype, ← hpair, Finset.sum_pair hab, ha, hb, zero_add]

end Ree.RationalEquationField
