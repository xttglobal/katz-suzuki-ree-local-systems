/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPublishedCover
import SuzukiGrossClosurePoint
import SuzukiGrossMonodromyApplication
import SuzukiGrossClosureComparison
import Full.SuzukiIntegration.HenselianRange

/-! The global Gross comparison on the specific common valued field,
with all embeddings, completed branch and Kummer markings chosen. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Module
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 80000
set_option backward.isDefEq.respectTransparency false
local notation "kbar" => GeometricConstants
local notation "F" => LaurentSeries kbar

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
  (P : PublishedSuzukiCover n C.value)

variable (K : ClosureKummerMark n C)
variable (ℓ : ℕ) [Fact ℓ.Prime]
/-- Use the published marked plane and Kummer ramification on the Gross
torsor. The three representation hypotheses are local irreducibility,
the Fourier chart kernel, and affine physical rigidity. -/
theorem closureNormalizedImage_free (hn : 1 ≤ n)
    (orbits : CompleteFibreInertiaOrbits (k := kbar) inverseGrossParameter C.value)
    (ramification : LaurentKummerRamification)
    (table : BorelDegreeBound n (AlgebraicClosure (fourthCoefficientField ℓ)))
    (exceptional : ExceptionalCharacters n (AlgebraicClosure (fourthCoefficientField ℓ))) :
    ∃ κ : kbarˣ, ∀ (desc : closedDescendedAction n C κ ℓ)
      [FiniteDimensional (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ)]
      (rank : finrank (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ) = D n),
      let r := (closedNormalizedAction n C κ ℓ desc).action
      let ext := suzukiScalarExtension n r rank
      Representation.IsIrreducible (ext.comp (closureInertiaMap n C)) →
      (chartBorelOverGross n κ C.Ω C.value (closure_chart_embedding n C κ)).ker ≤
        (r.comp (closureInertiaMap n C)).ker →
      AiryPhysicalRigidity (n := n) (closureTameInertia n C K) (closureInertiaMap n C)
        (closureKummerDeck n C K) ext (closureGrossQuotient n C P) →
      Nonempty (r.toHomUnits.range ≃* G n) := by
  letI := closure_extends_laurent n C
  let LF := completedCoverFieldFactor (wildInverseCoordinate (k := kbar)) P.Y P.p
  have tame := suzukiKummerBranchInputs (k := kbar) C.value C.dense n K.path K.action K.point
    K.regular ramification P.Y P.action P.p P.regular (P.tame K.path)
  obtain ⟨κ, compare⟩ := normalizedNativeSuzukiImage n C.value P.Y P.action P.p P.regular LF hn
    (closure_henselian_range_free n C LF.embedding) P.plane.coordinates orbits P.wild K.action K.point
    K.regular (closureTameInertia n C K) table exceptional tame.1 tame.2
  refine ⟨κ, ?_⟩
  intro desc fd rank r ext irred kernel rigid
  let a := closure_chart_embedding n C κ
  letI := embeddedChart_finite n C κ a
  exact compare a r rank (closure_henselian_subfield_free n C (embeddedChartField n κ a)) irred kernel rigid

end Suzuki.GrossMonodromy

/-! Generated copy for `Full/SuzukiIntegration`: the declarations above are those of `SuzukiGrossClosureComparison.lean` with `CompleteValuationTheory` / `IsometricAutomorphismExtension` removed and the `_free` replacements threaded through (suffix `_free`). -/
