/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossBorelInertia
public import Ree.GrossTameCyclicInertia
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! Off-marked geometric inertia acts freely on the Borel cosets.
Consequently its order divides q³ + 1, with exactly (q³ + 1)/|I| orbits. This
does not determine the number of branch points or the exact torus order. The
stronger classical classification is in Gross §1, citing Lusztig [L]. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

theorem reeBorel_range_card (n : ℕ) :
    Nat.card (matrixGroupBorel n).range = borelOrder n := by
  rw [← Nat.card_congr (MonoidHom.ofInjective (matrixGroupBorel_injective n)).toEquiv,
    borelGroup_card]

theorem reeBorel_range_index (n : ℕ) :
    (matrixGroupBorel n).range.index = q n ^ 3 + 1 := by
  have hpos : 0 < borelOrder n := by
    rw [← borelGroup_card]
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    borelOrder n * (matrixGroupBorel n).range.index = Nat.card (ReeMatrixGroup n) := by
      rw [← reeBorel_range_card]
      exact (matrixGroupBorel n).range.card_mul_index
    _ = borelOrder n * (q n ^ 3 + 1) := by rw [matrixGroup_card, reeOrder_eq]

abbrev ReeBorelCosets (n : ℕ) := ReeMatrixGroup n ⧸ (matrixGroupBorel n).range

theorem reeBorelCosets_card (n : ℕ) : Nat.card (ReeBorelCosets n) = q n ^ 3 + 1 :=
  reeBorel_range_index n

theorem reeGeometricStabilizer_coset_stabilizer (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hx : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠
      reeQuotientCurve n (markedPoint n))
    (x : ReeBorelCosets n) :
    MulAction.stabilizer (reeGeometricStabilizer n p) x = ⊥ := by
  induction x using Quotient.inductionOn' with | _ c
  apply le_antisymm ?_ bot_le
  intro g hg
  have he : ((g.val * c : ReeMatrixGroup n) : ReeBorelCosets n) = c := hg
  have hm : c⁻¹ * (g.val * c) ∈ (matrixGroupBorel n).range :=
    QuotientGroup.eq.mp he.symm
  obtain ⟨b, hb⟩ := hm
  have hconj : c * matrixGroupBorel n b * c⁻¹ = g.val := by
    rw [hb]
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  have hb1 := reeGeometricStabilizer_borel_conjugate_trivial n p hx c b
    (hconj.symm ▸ g.property)
  have hg1 : g.val = 1 := by simpa only [hb1, map_one, mul_one, mul_inv_cancel] using hconj.symm
  change g = 1
  exact Subtype.ext hg1

abbrev ReeInertiaCosetOrbits (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n) :=
  Quotient (MulAction.orbitRel (reeGeometricStabilizer n p) (ReeBorelCosets n))

theorem reeGeometricStabilizer_coset_orbits_mul_card (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hx : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠
      reeQuotientCurve n (markedPoint n)) :
    Nat.card (ReeInertiaCosetOrbits n p) * Nat.card (reeGeometricStabilizer n p) =
      q n ^ 3 + 1 := by
  have h := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd
    (reeGeometricStabilizer_coset_stabilizer n p hx))
  rw [Nat.card_prod, reeBorelCosets_card] at h
  exact h.symm

theorem reeGeometricStabilizer_card_dvd (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hx : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠
      reeQuotientCurve n (markedPoint n)) :
    Nat.card (reeGeometricStabilizer n p) ∣ q n ^ 3 + 1 :=
  ⟨Nat.card (ReeInertiaCosetOrbits n p), by
    rw [mul_comm]; exact (reeGeometricStabilizer_coset_orbits_mul_card n p hx).symm⟩

theorem reeGeometricStabilizer_coset_orbit_count (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hx : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠
      reeQuotientCurve n (markedPoint n)) :
    Nat.card (ReeInertiaCosetOrbits n p) =
      (q n ^ 3 + 1) / Nat.card (reeGeometricStabilizer n p) := by
  rw [← reeGeometricStabilizer_coset_orbits_mul_card n p hx,
    Nat.mul_div_cancel _ Nat.card_pos]

theorem reeGeometricStabilizer_cyclic_divisor (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hx : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠
      reeQuotientCurve n (markedPoint n)) :
    IsCyclic (reeGeometricStabilizer n p) ∧
      Nat.card (reeGeometricStabilizer n p) ∣ q n ^ 3 + 1 :=
  ⟨reeGeometricStabilizer_isCyclic n p hx, reeGeometricStabilizer_card_dvd n p hx⟩

end Ree.RationalEquationField
