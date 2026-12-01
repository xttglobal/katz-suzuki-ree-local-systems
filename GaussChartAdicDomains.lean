/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartValuedFinitePoints
import «Adic spaces».AdicSpectrum

/-! Rational discs in the valuation spectrum of the finite cover. The
restriction to the given ground-field valuation is taken up to valuation
equivalence, so the definitions allow arbitrary ranks. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Polynomial ValuationSpectrum
variable {L A : Type} [Field L] [CommRing A] [Algebra L[X] A]
private abbrev coeff : L →+* A := (algebraMap L[X] A).comp C

abbrev relativeValuationPoints (v : Valuation L NNReal) :=
  { w : ValuationSpectrum A // comap (coeff (L := L)) w = ofValuation v }

def valuationDisc (v : Valuation L NNReal) (c : L) (r : Lˣ) :
    Set (relativeValuationPoints (A := A) v) :=
  Subtype.val ⁻¹' basicOpen (algebraMap L[X] A (X-C c)) (coeff (A := A) (r : L))

theorem valuationDisc_open (v : Valuation L NNReal) (c : L) (r : Lˣ) :
    IsOpen (valuationDisc (A := A) v c r) :=
by
  apply continuous_subtype_val.isOpen_preimage
  exact TopologicalSpace.GenerateOpen.basic _ ⟨_, _, rfl⟩

private theorem coeffComparison (v : Valuation L NNReal) (w : relativeValuationPoints (A := A) v)
    (a b : L) : w.val.vle (coeff a) (coeff b) ↔ v a ≤ v b := by
  change (comap coeff w.val).vle a b ↔ _
  rw [w.property]
  rfl

theorem valuationDiscs_disjoint (v : Valuation L NNReal) (c d : L) (r s : Lˣ)
    (hr : v (r : L) < v (c-d)) (hs : v (s : L) < v (c-d)) :
    Disjoint (valuationDisc (A := A) v c r) (valuationDisc (A := A) v d s) := by
  rw [Set.disjoint_left]
  intro w hc hd
  letI : ValuativeRel A := w.val.toValuativeRel
  let a := ValuativeRel.valuation A
  have ord (u t : L) : a (coeff u) ≤ a (coeff t) ↔ v u ≤ v t :=
    a.vle_iff_le.symm.trans (coeffComparison v w u t)
  have st (u : L) (h : v u < v (c-d)) : a (coeff u) < a (coeff (c-d)) := by
    rw [lt_iff_not_ge, ord]
    exact not_le.mpr h
  have h₁ : a (algebraMap L[X] A (X-C c)) ≤ a (coeff (r : L)) := a.vle_iff_le.mp hc.1
  have h₂ : a (algebraMap L[X] A (X-C d)) ≤ a (coeff (s : L)) := a.vle_iff_le.mp hd.1
  have lt := a.map_sub_lt (h₂.trans_lt (st _ hs)) (h₁.trans_lt (st _ hr))
  have eq : algebraMap L[X] A (X-C d) - algebraMap L[X] A (X-C c) = coeff (c-d) := by
    simp only [map_sub, coeff, RingHom.comp_apply]
    abel
  rw [eq] at lt
  exact lt_irrefl _ lt

end Katz.GaussChartSpecialization
