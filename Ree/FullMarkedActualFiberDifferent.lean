/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullActualFiberOrbit
public import Ree.GrossMarkedCosets
public import Ree.MarkedOrbitFullSchemeDifferent
public import Ree.MarkedConjugateRamification
public import Ree.FullActualTameProfile
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! The entire full marked quotient fiber is the marked matrix orbit.
Every coefficient is the original exact marked exponent, and the full
marked fiber sum has q cubed plus one terms. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Classical BigOperators

def ReeFullQuotientFiber (n : ℕ) (b : gluedBaseScheme n) :=
  {x : gluedScheme n // reeQuotientCurve n x = b}

instance reeFullQuotientFiber_finite (n : ℕ) (b : gluedBaseScheme n) :
    Finite (ReeFullQuotientFiber n b) :=
  (reeQuotientCurve_finite_fiber n b).to_subtype

theorem reeFullMarkedFiber_eq_orbit (n : ℕ) :
    reeQuotientCurve n ⁻¹' {reeQuotientCurve n (markedPoint n)} = reeMarkedOrbit n := by
  ext x
  constructor
  · intro hx
    exact reeQuotientCurve_same_fiber_exists_action n (markedPoint n) x hx
  · rintro ⟨g, rfl⟩
    exact reeQuotientCurve_marked_orbit n g

def reeFullMarkedFiberOrbitEquiv (n : ℕ) :
    ReeFullQuotientFiber n (reeQuotientCurve n (markedPoint n)) ≃ reeMarkedOrbit n :=
  Equiv.subtypeEquivRight (fun x => Set.ext_iff.mp (reeFullMarkedFiber_eq_orbit n) x)

theorem reeFullMarkedFiber_card (n : ℕ) :
    Nat.card (ReeFullQuotientFiber n (reeQuotientCurve n (markedPoint n))) = q n ^ 3 + 1 :=
  (Nat.card_congr (reeFullMarkedFiberOrbitEquiv n)).trans (reeMarkedOrbit_card n)

theorem reeFullMarkedFiber_differential_length (n : ℕ) (x : gluedScheme n)
    (hx : reeQuotientCurve n x = reeQuotientCurve n (markedPoint n)) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x =
      (markedDifferentExponent n : ℕ∞) :=
  reeMarkedOrbit_full_scheme_differential_length n x
    ((Set.ext_iff.mp (reeFullMarkedFiber_eq_orbit n) x).mp hx)

theorem reeFullMarkedFiber_intrinsic_index (n : ℕ) (x : gluedScheme n)
    (hx : reeQuotientCurve n x = reeQuotientCurve n (markedPoint n)) :
    Ladic.schemeStalkRamificationIndex (reeQuotientCurve n) x = borelOrder n := by
  obtain ⟨g, rfl⟩ := (Set.ext_iff.mp (reeFullMarkedFiber_eq_orbit n) x).mp hx
  simpa only [inv_inv] using reeMarkedConjugate_full_scheme_index n g⁻¹

theorem reeFullQuotient_differential_length_ne_top (n : ℕ) (x : gluedScheme n) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x ≠ ⊤ := by
  by_cases hx : reeQuotientCurve n x = reeQuotientCurve n (markedPoint n)
  · rw [reeFullMarkedFiber_differential_length n x hx]
    simp
  · exact reeFullQuotient_offMarked_differential_length_ne_top n x hx

def reeFullActualFiberDifferentialSum (n : ℕ) (b : gluedBaseScheme n) : ℕ∞ :=
  ∑' z : ReeFullQuotientFiber n b, Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) z.val

theorem reeFullMarked_actual_fiber_differential_sum (n : ℕ) :
    reeFullActualFiberDifferentialSum n (reeQuotientCurve n (markedPoint n)) =
      (((q n ^ 3 + 1) * markedDifferentExponent n : ℕ) : ℕ∞) := by
  letI : Fintype (ReeFullQuotientFiber n (reeQuotientCurve n (markedPoint n))) := Fintype.ofFinite _
  have hlen : ∀ z : ReeFullQuotientFiber n (reeQuotientCurve n (markedPoint n)),
      Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) z.val =
        (markedDifferentExponent n : ℕ∞) := fun z => reeFullMarkedFiber_differential_length n z.val z.property
  rw [reeFullActualFiberDifferentialSum, tsum_fintype]
  simp only [hlen, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul,
    ← Nat.card_eq_fintype_card, reeFullMarkedFiber_card]

end Ree.RationalEquationField
