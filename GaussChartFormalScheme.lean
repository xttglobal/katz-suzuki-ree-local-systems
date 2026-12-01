/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartConstantThickening
import GaussChartGenericFiber
import FormalSchemes.FormalScheme
import FormalSchemes.SpfFunctorial

/-! The bounded algebra of each finite free chart gives an affine formal
scheme. Its global functions are the bounded algebra, and its underlying
space is the spectrum of every infinitesimal thickening. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 750000
set_option quotPrecheck false
variable {L k : Type} [Field L] [Field k] (v : Valuation L NNReal) (c : k →+* L)
  (unit : ∀ x : k, x ≠ 0 → v (c x) = 1)
  (D : Type) [CommRing D] [Algebra k[X] D] [Module.Free k[X] D] [Module.Finite k[X] D]
  (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "Ochart" => boundedConstantPullback v c unit D
local notation "Idef" => Ideal.span {chartUniformizer v c unit D π small}

abbrev boundedChartAdicRing : @IsAdicRing Ochart _ (Idef).adicTopology Idef :=
by
  letI := (Idef).adicTopology
  exact { isAdic := rfl, toIsAdicComplete := boundedChart_complete v c unit D π nz small }

def boundedChartSpf : FormalScheme.{0} := by
  letI := (Idef).adicTopology
  letI := boundedChartAdicRing v c unit D π nz small
  exact FormalScheme.Spf Idef

def boundedChartSpfGlobalSections :
    ((boundedChartSpf v c unit D π nz small).toLocallyRingedSpace.presheaf.obj (Opposite.op ⊤) : Type) ≃+* Ochart := by
  letI := (Idef).adicTopology
  letI := boundedChartAdicRing v c unit D π nz small
  exact FormalSpectrum.globalSectionsEquiv Idef

def boundedChartSpfThickening (m : ℕ) (hm : m ≠ 0) :
    (boundedChartSpf v c unit D π nz small).carrier ≃ₜ PrimeSpectrum (Ochart ⧸ Idef ^ m) := by
  letI := (Idef).adicTopology
  letI := boundedChartAdicRing v c unit D π nz small
  exact FormalSpectrum.thickeningHomeomorph Idef m hm

end Katz.GaussChartSpecialization
