/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualMarkedValuationWeakApproximation
public import Ladic.RankOneAbsoluteValueTopology
public import Ree.RationalEquationCompletion
public import Ladic.FiniteValuedSubfield

/-! Simultaneous density of the original equation field in the completed
Laurent field, with one coordinate for every distinct conjugate marked
valuation ring. The diagonal uses the original full invariant-field Galois
action. This is the completed weak-approximation input for the
global-to-local trace argument. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
set_option backward.isDefEq.respectTransparency false

local instance reeEmbeddedFieldValued (n : ℕ) :
    Valued (embeddedField n) (LaurentTower.valuationRing n).ValueGroup := by
  letI : ((LaurentTower.valuation n).comap (embeddedField n).toSubfield.subtype).IsNontrivial := by
    change (valuation n).IsNontrivial
    infer_instance
  exact Ladic.valuedSubfield (embeddedField n).toSubfield

local instance reeEmbeddedFieldValuedRankOne (n : ℕ) :
    (Valued.v : Valuation (embeddedField n) (LaurentTower.valuationRing n).ValueGroup).RankOne :=
  reeMarkedValuationRankOne n

def reeMarkedCompletionMap (n : ℕ) (i : ReeOriginalMarkedValuationOrbit n) :
    WithAbs (reeMarkedOrbitAbsoluteValue n i) →+* LaurentTower.Extension n :=
  (embeddedField n).toSubfield.subtype.comp
    (Ladic.conjugateRankOneToValued
      (Γ := (LaurentTower.valuationRing n).ValueGroup) (reeMarkedValuationInverse n i))

theorem reeMarkedCompletionMap_continuous (n : ℕ) (i : ReeOriginalMarkedValuationOrbit n) :
    Continuous (reeMarkedCompletionMap n i) :=
  continuous_subtype_val.comp (Ladic.conjugateRankOneToValued_continuous
    (Γ := (LaurentTower.valuationRing n).ValueGroup) (reeMarkedValuationInverse n i))

theorem reeMarkedCompletionMap_denseRange (n : ℕ) (i : ReeOriginalMarkedValuationOrbit n) :
    DenseRange (reeMarkedCompletionMap n i) :=
  (embedding_denseRange n).comp
    (Ladic.conjugateRankOneToValued_bijective
      (Γ := (LaurentTower.valuationRing n).ValueGroup) (reeMarkedValuationInverse n i)).surjective.denseRange
    continuous_subtype_val

def reeMarkedCompletedDiagonal (n : ℕ) (x : embeddedField n) :
    (i : ReeOriginalMarkedValuationOrbit n) → LaurentTower.Extension n :=
  fun i => (reeMarkedValuationInverse n i x : LaurentTower.Extension n)

theorem reeMarkedCompletedDiagonal_denseRange (n : ℕ) :
    DenseRange (reeMarkedCompletedDiagonal n) := by
  have hp : DenseRange (Pi.map (fun i => reeMarkedCompletionMap n i)) :=
    DenseRange.piMap (fun i => reeMarkedCompletionMap_denseRange n i)
  have hc : Continuous (Pi.map (fun i => reeMarkedCompletionMap n i)) :=
    continuous_pi (fun i => (reeMarkedCompletionMap_continuous n i).comp (continuous_apply i))
  exact hp.comp (reeActualMarkedValuation_weakApproximation n) hc

end Ree.RationalEquationField
