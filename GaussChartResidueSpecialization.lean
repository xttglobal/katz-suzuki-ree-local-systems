/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecializationSpace
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-! For the bounded charts of the Suzuki and Ree families the continuous
specialization map lands in the smooth residue curve. -/
noncomputable section
namespace Katz.FormalSpecialization
open PrimeSpectrum
variable {R : Type*} [CommRing R]

def radicalSpecHomeomorph (I : Ideal R) :
    PrimeSpectrum (R ⧸ I) ≃ₜ PrimeSpectrum (R ⧸ I.radical) := by
  let f := Ideal.Quotient.factor (I.le_radical)
  have surj : Function.Surjective f := Ideal.Quotient.factor_surjective _
  have nil : RingHom.ker f ≤ nilradical (R ⧸ I) := by
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I.radical a = 0 at hx
    obtain ⟨m,hm⟩ := Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact mem_nilradical.mpr ⟨m, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hm⟩
  have H := PrimeSpectrum.isHomeomorph_comap f (fun x => ⟨1,by decide, by simpa using surj x⟩) nil
  exact (IsHomeomorph.homeomorph _ H).symm

end Katz.FormalSpecialization

namespace Katz.GaussChartSpecialization
open Ladic Polynomial AlgebraicGeometry Katz.FormalSpecialization
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 115000
variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {constants : k →+* L}
  {unit : ∀ x : k, x ≠ 0 → v (constants x) = 1}
  {a : L} {r : Lˣ} {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
  [Module.Free k[X] D] [Module.Finite k[X] D] [IsReduced D]
  (red : GaussSectionReduction v constants unit) (model : ChartModelEquiv v constants a r A D)
  (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "par" => chartUniformizer v constants unit D π small
local notation "Idef" => Ideal.span {par}
local notation "SpfChart" => boundedChartSpf v constants unit D π nz small

def boundedChartSpfReduction : (SpfChart).carrier ≃ₜ PrimeSpectrum D :=
  (radicalSpecHomeomorph Idef).trans
    (PrimeSpectrum.homeomorphOfRingEquiv (canonicalChart_reducedSpecialFiber red model π nz small))

def genericToResidueCurve :
    letI := (Idef).adicTopology
    ContinuousMap (genericPoints par) (PrimeSpectrum D) := by
  letI := (Idef).adicTopology
  letI := boundedChartAdicRing v constants unit D π nz small
  let e := boundedChartSpfReduction red model π nz small
  exact ⟨fun w => e (specialization par w), e.continuous.comp (specialization_continuous par)⟩

end Katz.GaussChartSpecialization
