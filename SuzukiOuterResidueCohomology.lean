/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiOuterResidueCompactification
import GaussChartSpecialization
import Ladic.SuzukiQuadraticNativeCoherentGenus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The source rank in the Suzuki specialization. The cohomological inputs
are finite disjoint union, localization on one-punctured curves, and the
degree-one Betti–genus comparison for a smooth proper curve. -/
noncomputable section
namespace Suzuki
open AlgebraicGeometry CategoryTheory Ladic Module
open Katz.GaussChartSpecialization

abbrev OuterResidueLocalHOne (n : ℕ) (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E] :=
  (largeCoefficientGlobalCohomology E (quadraticGluedCurve (K := GeometricConstants) n) 1).obj
    (SheafOfModules.unit (largeCoefficientRing (quadraticGluedCurve (K := GeometricConstants) n) E))

/-- Only the standard comparisons on the source curves are used to compute the
rank. The coherent genus and the number of discs come from the verified model. -/
theorem outerResidueCompactHOne_finrank (n : ℕ) (E : Type)
    [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    (finiteUnionOnePuncture : CompactHOne E (outerResidueOpen n) ≃ₗ[E]
      (OuterResidueLabel n → OuterResidueLocalHOne n E))
    (bettiGenus : finrank E (OuterResidueLocalHOne n E) =
      2 * finrank GeometricConstants (QuadraticNativeStructureDerivedCohomology
        (K := GeometricConstants) n 1)) :
    finrank E (CompactHOne E (outerResidueOpen n)) = 2 * D n := by
  classical
  letI : Fintype (SuzukiField n) := Fintype.ofFinite _
  have hdim : finrank E (OuterResidueLocalHOne n E) = 2 * h n :=
    bettiGenus.trans (congrArg (2 * ·)
      (quadraticNativeStructureDerivedHOne_finrank_eq (K := GeometricConstants) n))
  letI : FiniteDimensional E (OuterResidueLocalHOne n E) :=
    Module.finite_of_finrank_pos (by rw [hdim]; exact Nat.mul_pos (by decide) (h_pos n))
  rw [finiteUnionOnePuncture.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, hdim, smul_eq_mul]
  change Fintype.card (SuzukiField n)ˣ * (2 * h n) = 2 * D n
  rw [Fintype.card_units, ← Nat.card_eq_fintype_card, field_card, D]
  ac_rfl

end Suzuki
