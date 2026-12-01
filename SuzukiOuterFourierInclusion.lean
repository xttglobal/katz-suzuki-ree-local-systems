/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiSummandDimension
import SuzukiChartInertia
import SuzukiGeometricInertiaAction
import SuzukiDescendedFourierStalk
import SuzukiOuterGeometricCompactification
import SuzukiOuterResidueCohomology
import SuzukiOuterLocalization
import SuzukiAmbientRank

/-! Local factorization in the original descended Fourier coordinate.
The group used for restriction is the valuation-preserving automorphism
group over the tame quotient field. -/
noncomputable section
namespace Suzuki.OuterFourier
open AlgebraicGeometry CategoryTheory Ladic Polynomial
open Katz.GaussChartSpecialization
open Suzuki.FiniteCoverStalk
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev Base := InertiaPoint.Base
abbrev t (n : ℕ) := secondParameterUnit n ^ D n

section
variable (n : ℕ) {Ω : Type} [Field Ω] [Algebra (OuterChartField n) Ω] [IsAlgClosed Ω] [CharP Ω 2]
variable {k : Type} [Field k] [CharP k 2] [Algebra k (OuterChartField n)]
abbrev b := InertiaPoint.b (k := k) (Ω := Ω) n
abbrev V (ℓ : ℕ) [Fact ℓ.Prime] := CoverInclusion.geomV (DescendedFibre.family (k := k) n) ℓ (b (k := k) (Ω := Ω) n)

variable {P : Scheme} (p : P ⟶ Spec (.of (OuterChartField n))) [IsProper p]
  (j : Spec (.of (OuterOriginalAlgebra n)) ⟶ P) [IsOpenImmersion j]
  (hOver : j ≫ p = outerAffineStructure n)

abbrev jΩ := outerGeometricProperOpen n (Ω := Ω) p j hOver
abbrev pΩ := outerGeometricProperStructure n (Ω := Ω) p

/-- The Fourier inclusion and the outer-chart injection now have the
identical ambient space and semilinear action. -/
theorem FourierInclusion (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    (baseChange : FiniteCoverBaseChange ℓ) :
    CoverInclusion.Embeds (DescendedFibre.family (k := k) n) ℓ (b (k := k) (Ω := Ω) n)
      (fun σ : Ω ≃ₐ[OuterChartField n] Ω => (geometricFieldIso σ).hom)
      (parameterPoint_fixed (k := k) (↑(t n)⁻¹ : OuterChartField n))
      (fun σ => compactHOneAction (fourthCoefficientField ℓ) (outerGeometricProperPairAut n p j hOver σ)) := by
  apply DescendedFibre.descendedFourierStalk_embeds (k := k) n ℓ hℓ baseChange (t n)
    (jΩ (Ω := Ω) n p j hOver) (pΩ (Ω := Ω) n p)
    (outerGeometricProperOpen_over n p j hOver)
  · intro σ
    rw [outerGeometricProperPairAut_affine]
    apply DescendedFibre.tensorOverTotal
    intro x
    simp [outerGeometricAmbientAut, tensorCoefficientAut]
  · exact fun σ => outerGeometricProperAut_over n p σ

end
end Suzuki.OuterFourier
