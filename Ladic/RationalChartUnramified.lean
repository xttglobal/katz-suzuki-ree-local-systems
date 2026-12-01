/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalChartKaehler
public import Mathlib.RingTheory.Unramified.Locus

/-! The exact unramified locus of the rational chart is the basic open
defined by its Wronskian. No separability or finite-type assumption is
needed: the explicit cyclic differential presentation supplies finiteness. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [CommRing K]

theorem rationalChart_unramifiedLocus (P Q : K[X]) :
    letI := rationalChartTargetAlgebra P Q
    letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
    Algebra.unramifiedLocus K[X] (rationalChartRing Q) =
      (PrimeSpectrum.basicOpen (rationalChartPolynomialMap Q (wronskian Q P)) : Set _) := by
  letI := rationalChartTargetAlgebra P Q
  letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
  letI : Module.Finite (rationalChartRing Q) Ω[rationalChartRing Q⁄K[X]] :=
    Module.Finite.of_surjective (rationalChartKaehlerEquiv P Q).symm.toLinearMap
      (rationalChartKaehlerEquiv P Q).symm.surjective
  rw [Algebra.unramifiedLocus_eq_compl_support, Module.support_eq_zeroLocus,
    rationalChartKaehler_annihilator, PrimeSpectrum.zeroLocus_span,
    PrimeSpectrum.basicOpen_eq_zeroLocus_compl]

theorem rationalChart_isUnramifiedAt_iff (P Q : K[X])
    (p : PrimeSpectrum (rationalChartRing Q)) :
    letI := rationalChartTargetAlgebra P Q
    letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
    Algebra.IsUnramifiedAt K[X] p.asIdeal ↔
      rationalChartPolynomialMap Q (wronskian Q P) ∉ p.asIdeal := by
  letI := rationalChartTargetAlgebra P Q
  letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
  change p ∈ Algebra.unramifiedLocus K[X] (rationalChartRing Q) ↔ _
  rw [rationalChart_unramifiedLocus]
  rfl

theorem rationalChart_awayWronskian_formallyUnramified (P Q : K[X]) :
    letI := rationalChartTargetAlgebra P Q
    letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
    Algebra.FormallyUnramified K[X]
      (Localization.Away (rationalChartPolynomialMap Q (wronskian Q P))) := by
  letI := rationalChartTargetAlgebra P Q
  letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
  apply Algebra.basicOpen_subset_unramifiedLocus_iff.mp
  rw [rationalChart_unramifiedLocus]

end Ladic
