/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyImage
import SuzukiGrossMonodromyLisse
import SuzukiOuterFourierInclusion

/-! Transfer to Katz's original Suzuki Airy family by Corollary 8.5
of Alpöge–Katz–Navarro–O'Brien–Tiep. The published input identifies
the two geometric groups up to change of bases. The finite matrix image
of the normalized descent is supplied separately by the Gross comparison. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Polynomial
set_option autoImplicit false

local notation "kbar" => GeometricConstants
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra (LaurentSeries kbar) Ω]
  (n : ℕ) (κ : kbarˣ) (ℓ : ℕ) [Fact ℓ.Prime]

abbrev scaledTorusPoint :=
  (descendedPoint (k := kbar) (Ω := Ω) grossInverseUnit) ≫ grossToDescendedSchemeMap n κ

section AtPoint
variable (u : Spec (.of Ω) ⟶ multiplicativeLine kbar)
  (z : Spec (.of Ω) ⟶ Spec (.of kbar[X])) (hz : u ≫ affineInclusion kbar = z)

abbrev suzukiFamilyStalkAction (f : W₂ kbar[X][X]) :=
  LisseStalkMonodromy (E := fourthCoefficientField ℓ) (affineInclusion kbar)
    u z hz (CoverInclusion.V f ℓ)

end AtPoint

variable (u : Spec (.of Ω) ⟶ multiplicativeLine kbar)
  (zA zD : Spec (.of Ω) ⟶ Spec (.of kbar[X]))
  (hA : u ≫ affineInclusion kbar = zA)
  (hD : scaledTorusPoint (Ω := Ω) n κ ≫ affineInclusion kbar = zD)
  (airy : suzukiFamilyStalkAction ℓ u zA hA (actualAiryFamilyPhase (K := kbar) n))
  (desc : suzukiFamilyStalkAction ℓ (scaledTorusPoint (Ω := Ω) n κ) zD hD
    (DescendedFibre.family (k := kbar) n))
variable [FiniteDimensional (fourthCoefficientField ℓ)
    ((pointSections (fourthCoefficientField ℓ) zA).obj (CoverInclusion.V (actualAiryFamilyPhase (K := kbar) n) ℓ))]
  [FiniteDimensional (fourthCoefficientField ℓ)
    ((pointSections (fourthCoefficientField ℓ) zD).obj (CoverInclusion.V (DescendedFibre.family (k := kbar) n) ℓ))]
  (rankA : Module.finrank (fourthCoefficientField ℓ)
    ((pointSections (fourthCoefficientField ℓ) zA).obj (CoverInclusion.V (actualAiryFamilyPhase (K := kbar) n) ℓ)) = D n)
  (rankD : Module.finrank (fourthCoefficientField ℓ)
    ((pointSections (fourthCoefficientField ℓ) zD).obj (CoverInclusion.V (DescendedFibre.family (k := kbar) n) ℓ)) = D n)

/-- The published comparison in Corollary 8.5, expressed on the
algebraic geometric groups of the two displayed sheaves. Conjugation
accounts for independent bases and independent geometric base points. -/
def aknotDescentComparison : Prop :=
  let HA := (suzukiScalarExtension n airy.action rankA).toHomUnits.range
  let HD := (suzukiScalarExtension n desc.action rankD).toHomUnits.range
  ∃ c : (Module.End (AlgebraicClosure (fourthCoefficientField ℓ)) (W n (AlgebraicClosure (fourthCoefficientField ℓ))))ˣ,
    geometricMatrixPoints (D n) HA = (MulAut.conj c) ⁻¹' geometricMatrixPoints (D n) HD

/-- Both conclusions for the original Airy sheaf: its matrix image
is the finite Suzuki group, and it already equals its Zariski closure. -/
theorem originalAiryGeometricImage
    (invariance : FrobeniusFactorEtaleInvariance)
    (comparison : aknotDescentComparison n κ ℓ u zA zD hA hD airy desc rankA rankD)
    (normalized : Nonempty
      ((desc.action.comp (grossToDescendedFundamentalGroup (Ω := Ω) n κ)).toHomUnits.range ≃* G n)) :
    let H := (suzukiScalarExtension n airy.action rankA).toHomUnits.range
    geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) := by
  obtain ⟨_, ⟨e⟩⟩ := descendedGeometricMatrixImage n κ desc.action rankD invariance normalized
  letI := Finite.of_injective _ e.injective
  obtain ⟨c, hc⟩ := comparison
  obtain ⟨he, ⟨f⟩⟩ := finite_image_of_conjugate_closures (D n) _ _ (MulAut.conj c) hc
  exact ⟨he, ⟨f.trans e⟩⟩

end Suzuki.GrossMonodromy
