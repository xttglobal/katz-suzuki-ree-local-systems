/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ChartSpecializationCohomology
import GaussChartSmoothLevels

/-! The external smooth formal specialization theorem on the rings and
morphism of analytic and algebraic étale sites.

For a smooth formal scheme over the valuation ring of a complete algebraically
closed nonarchimedean field, prime-to-residue-characteristic finite constant
coefficients have trivial higher nearby cycles, and their degree-zero nearby
cycles are the original constant sheaf. Berkovich, *Vanishing cycles for formal
schemes*, Invent. Math. 115 (1994), Cor. 5.4 and the spectral sequence of
Cor. 4.5(iii), https://www.wisdom.weizmann.ac.il/~vova/Inven_1994_115_formal.pdf.
For a complete discrete field of definition one may instead use Berkovich,
*Vanishing cycles for formal schemes II*, Cor. 3.7, on the geometric tube.

The restriction to the constant smooth affine formal models appearing here
is stated on the rational-localization and finite-étale affinoid basis. The
map is specialization on every affinoid test via its reduced integral ring.
The theorem is an explicit input; identifying this presentation with the
classical analytic étale site belongs to applying that published comparison. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open CategoryTheory AlgebraicGeometry Polynomial Ladic Katz.Affinoid Katz.Affinoid.TatePair
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {L k A D : Type} [Field L] [Field k] [CommRing A] [Algebra L[X] A]
    [CommRing D] [Algebra k[X] D] [Module.Free k[X] D] [Module.Finite k[X] D]
    {v : Valuation L NNReal} {c : k →+* L} {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {t : Lˣ}
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a t A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "V" => completedChartPair red model π nz small
def ordinarySpecializationBasis : (Neighborhood V)ᵒᵖ ⥤ Over (Spec (.of D)) :=
  formalReductionOnBasis V (genericIntoPlus red model π nz small)
    (chartUniformizer v c unit D π small) (residueSection (v := v) (c := c) (unit := unit) (D := D))

/-- Berkovich's smooth ordinary comparison specialized to the full special
fibre of a bounded constant chart. No properness is needed for ordinary H. -/
def SmoothFormalOrdinaryComparison (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ {L k A D : Type} [Field L] [Field k] [IsAlgClosed L] [IsAlgClosed k]
    [NeZero (ℓ : k)] [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] {v : Valuation L NNReal}
    [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
    {c : k →+* L} {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {t : Lˣ}
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a t A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1),
    Smooth (Spec.map (CommRingCat.ofHom ((algebraMap k[X] D).comp C))) →
    ∀ [h : (ordinarySpecializationBasis red model π nz small).IsCocontinuous
        (etaleTopology (completedChartPair red model π nz small)) (Scheme.etaleTopology.over (Spec (.of D)))]
      (r q : ℕ), Function.Bijective (Katz.AnalyticSite.geometricCohomology
        (ordinarySpecializationBasis red model π nz small)
        (etaleTopology (completedChartPair red model π nz small)) (Scheme.etaleTopology.over (Spec (.of D)))
        (AddCommGrpCat.of (ULift.{1} (ZMod (ℓ^r)))) q)

end Katz.GaussChartSpecialization
