/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RankOneAbsoluteValue
public import Ree.GrossMarkedInertia
public import Mathlib.RingTheory.Valuation.Discrete.RankOne

/-! Finite weak approximation at the full Ree orbit of the original marked
valuation. The valuations come from the original equation field, original
valuation ring and full invariant-field Galois group. This is the
simultaneous approximation input for the quotient-completion proof. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open scoped Pointwise

abbrev ReeOriginalMarkedValuationOrbit (n : ℕ) :=
  MulAction.orbit (embeddedField n ≃ₐ[reeInvariantField n] embeddedField n) (valuationRing n)

instance reeOriginalMarkedValuationOrbitFinite (n : ℕ) :
    Finite (ReeOriginalMarkedValuationOrbit n) :=
  (Finite.finite_mulAction_orbit
    (M := embeddedField n ≃ₐ[reeInvariantField n] embeddedField n) (valuationRing n)).to_subtype

def reeMarkedValuationRepresentative (n : ℕ) (i : ReeOriginalMarkedValuationOrbit n) :
    embeddedField n ≃ₐ[reeInvariantField n] embeddedField n :=
  (MulAction.mem_orbit_iff.mp i.property).choose

theorem reeMarkedValuationRepresentative_spec (n : ℕ) (i : ReeOriginalMarkedValuationOrbit n) :
    reeMarkedValuationRepresentative n i • valuationRing n = i.val :=
  (MulAction.mem_orbit_iff.mp i.property).choose_spec

def reeMarkedValuationInverse (n : ℕ) (i : ReeOriginalMarkedValuationOrbit n) :
    embeddedField n ≃+* embeddedField n :=
  (reeMarkedValuationRepresentative n i)⁻¹.toRingEquiv

theorem reeMarkedValuationInverse_ring (n : ℕ) (i : ReeOriginalMarkedValuationOrbit n) :
    (valuation n).valuationSubring.comap (reeMarkedValuationInverse n i).toRingHom = i.val := by
  rw [← reeMarkedValuationRepresentative_spec n i]
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  rfl

noncomputable instance reeMarkedValuationRankOne (n : ℕ) : (valuation n).RankOne :=
  Valuation.IsRankOneDiscrete.rankOne (valuation n) (e := 2) (by norm_num)

def reeMarkedOrbitAbsoluteValue (n : ℕ) (i : ReeOriginalMarkedValuationOrbit n) :
    AbsoluteValue (embeddedField n) ℝ :=
  Ladic.conjugateRankOneAbsoluteValue (valuation n) (reeMarkedValuationInverse n i)

theorem reeMarkedOrbitAbsoluteValue_pairwise (n : ℕ) :
    Pairwise fun i j : ReeOriginalMarkedValuationOrbit n =>
      ¬ (reeMarkedOrbitAbsoluteValue n i).IsEquiv (reeMarkedOrbitAbsoluteValue n j) := by
  intro i j hij
  apply Ladic.conjugateRankOneAbsoluteValue_inequivalent
  rw [reeMarkedValuationInverse_ring, reeMarkedValuationInverse_ring]
  exact fun he => hij (Subtype.ext he)

theorem reeActualMarkedValuation_weakApproximation (n : ℕ) :
    DenseRange (fun x : embeddedField n => fun i : ReeOriginalMarkedValuationOrbit n =>
      (WithAbs.equiv (reeMarkedOrbitAbsoluteValue n i)).symm x) := by
  exact Ladic.conjugateRankOneAbsoluteValue_weakApproximation (valuation n)
    (reeMarkedValuationInverse n) (fun i j hij => by
      change (valuation n).valuationSubring.comap (reeMarkedValuationInverse n i).toRingHom ≠
        (valuation n).valuationSubring.comap (reeMarkedValuationInverse n j).toRingHom
      rw [reeMarkedValuationInverse_ring, reeMarkedValuationInverse_ring]
      exact fun he => hij (Subtype.ext he))

end Ree.RationalEquationField
