/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGeometricMonodromyFromFiniteMieda
import ReeSignedFiniteTorsorSpecialization
import ReeSignedGenericTorsorRestriction
import ReeSignedCyclicChartEquivariance
import FiniteNativeBigEtaleComparison

/-! The original affine geometric image from the finite-coefficient adic
comparison. The two restrictions are specified by what they do to finite
torsors. The scheme-coordinate squares are consequences. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Katz.AnalyticSite Katz.FiniteCoefficients
open Katz.GaussChartSpecialization Ree.LaurentTower Ree.DefiningField.PrymModel Suzuki.GrossMonodromy
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500
set_option Elab.async false
universe u v w

private theorem relativeComparisonOnNamedCharts
    {I R : Type} [CommRing R] {C : I → Type} [∀ i, CommRing (C i)] {Q : Scheme.{0}}
    (j' : Spec (CommRingCat.of R) ⟶ Q) (f' : ∀ i, R →+* C i)
    (gen : ∀ i, Spec (CommRingCat.of (C i)) ⟶ Q)
    (fac : ∀ i, Spec.map (CommRingCat.ofHom (f' i)) ≫ j' = gen i)
    (p r : ℕ) [Fact p.Prime] (torsors : FiniteCyclicAffineTorsorRealization p r)
    {V Z : Type*} [AddCommGroup V] [AddCommGroup Z]
    (hansen : schemeChartLevel (fun i => Spec (CommRingCat.of (C i))) p r ≃+ V)
    (huber : ellAdicFiniteHOne Q p r ≃+ Z) (restrict : Z →+ V)
    (relative : ∀ b i, torsors.cover (C i) (hansen.symm (restrict b) i) =
      finiteActionClassMap (finiteEtaleAlong (f' i))
        (torsors.cover R (ellAdicFiniteCohomologyPullback j' p r 1 (huber.symm b)))) :
    ∀ y, restrict (huber y) = hansen (schemeChartRestriction gen p r y) := by
  have he : (fun i => Spec.map (CommRingCat.ofHom (f' i)) ≫ j') = gen := funext fac
  rw [← he]
  exact affineComparisonOfRelativeTorsors (C := C) j' f' p r torsors hansen huber restrict relative

variable {n : ℕ} (hn : 1 ≤ n) (valued : LaurentCompletionTheory) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "k₀" => LaurentTower.Constants n
local notation "L₁" => (reeSignedCompletion hn valued).L
local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn valued).embed
local notation "P" => InfinityChart.gluedCurve n (sv : L₁) (sv).ne_zero
local notation "P₀" => reeResidueProper n k₀
local notation "j₀" => reeResidueOpen n k₀
local notation "j" => originalGeometryFibreOpen n (sv : L₁) (sv).ne_zero
local notation "D₀" => ReeChartResidue n k₀
local notation "f" => signedTorsorRestrictionRingHom hn valued
local notation "C₁" => fun i : ChartLabels n => (signedGenericTorsorRing hn valued i : Type)
local notation "d" => algebraicResidueInclusion (D := D₀) j₀

/-- For the signed charts, the three group objects represent ordinary
cohomology of the chart union and the proper curve, and compact cohomology
of the chart union. The external geometric facts are Huber and Hansen
comparison, ordinary smooth specialization, its action on finite covers,
and the compact transfer identity in Mieda's proof of Theorem 2.8. -/
structure FiniteAdicTorsorComparison
    {I R : Type} [CommRing R] {S C : I → Type} [∀ i, CommRing (S i)] [∀ i, CommRing (C i)]
    {X Y Q : Scheme.{0}} (j₀' : X ⟶ Y) [Mono j₀'] (j' : Spec (CommRingCat.of R) ⟶ Q)
    (d' : ∀ i, Spec (CommRingCat.of (S i)) ⟶ Y) (f' : ∀ i, R →+* C i)
    (p r : ℕ) [Fact p.Prime] (torsors : FiniteCyclicAffineTorsorRealization p r)
    (liftCover : ∀ i, FiniteCyclicActionClass p r (S i) → FiniteCyclicActionClass p r (C i)) where
  chartOrdinary : Ab.{u}
  properOrdinary : Ab.{v}
  chartCompact : Ab.{w}
  hansen : schemeChartLevel (fun i => Spec (CommRingCat.of (C i))) p r ≃+ chartOrdinary
  huber : ellAdicFiniteHOne Q p r ≃+ properOrdinary
  ordinary : schemeChartLevel (fun i => Spec (CommRingCat.of (S i))) p r ≃+ chartOrdinary
  restrict : properOrdinary →+ chartOrdinary
  spc : finiteCompactClass j₀' p r →+ chartCompact
  forget : chartCompact →+ chartOrdinary
  extend : chartCompact →+ properOrdinary
  relative : ∀ b i, torsors.cover (C i) (hansen.symm (restrict b) i) =
    finiteActionClassMap (finiteEtaleAlong (f' i))
      (torsors.cover R (ellAdicFiniteCohomologyPullback j' p r 1 (huber.symm b)))
  lift : ∀ z i, torsors.cover (C i) (hansen.symm (ordinary z) i) =
    liftCover i (torsors.cover (S i) (z i))
  extension : ∀ w, restrict (extend w) = forget w
  compactSpecialization : ∀ z, ordinary.symm (forget (spc z)) =
    schemeChartRestriction d' p r (finiteCompactToNative j₀' p r z)

/-- The affine open, its chart ring maps and the generic fibers of the
inverse finite étale reductions are fixed by the signed Ree model. -/
abbrev SignedFiniteAdicTorsorComparison (r : ℕ+) (henselian : HenselianFiniteEtaleEquivalence)
    (torsors : FiniteCyclicAffineTorsorRealization ℓ r) :=
  FiniteAdicTorsorComparison.{u,v,w} (C := C₁) j₀ j d f ℓ r torsors
    (signedGenericCyclicLift hn valued ℓ r henselian)

def SignedFiniteAdicTorsorComparison.toMieda {r : ℕ+} {henselian : HenselianFiniteEtaleEquivalence}
    {torsors : FiniteCyclicAffineTorsorRealization ℓ r}
    (a : SignedFiniteAdicTorsorComparison.{u,v,w} hn valued ℓ r henselian torsors) :
    SignedFiniteMiedaDiagram.{u,v,w} hn valued ℓ r where
  chartOrdinary := a.chartOrdinary
  properOrdinary := a.properOrdinary
  chartCompact := a.chartCompact
  hansen := a.hansen
  huber := a.huber
  restrict := a.restrict
  cosp := a.ordinary.symm.toAddMonoidHom
  spc := a.spc
  extend := a.extend
  generic := relativeComparisonOnNamedCharts (C := C₁) j f (signedAlgebraicGenericMap hn valued)
    (signedTorsorRestrictionRingHom_spec hn valued) ℓ r torsors a.hansen a.huber a.restrict a.relative
  smooth := a.ordinary.symm.injective
  special := signedFiniteSpecialSquare_of_torsorSpecialization hn valued ℓ r henselian torsors a.hansen
    a.ordinary.toAddMonoidHom a.ordinary.symm.toAddMonoidHom a.ordinary.left_inv a.lift
  mieda := fun z => by
    change a.ordinary.symm (a.restrict (a.extend (a.spc z))) = _
    rw [a.extension]
    exact a.compactSpecialization z

local notation "E" => primeCoefficientField 3 ℓ

theorem katzOriginalReeGeometricMonodromyOfAdicTorsors
    (hℓ : ℓ ≠ 3) (pointed : PointedLisseFunctoriality ℓ E)
    (localization : SmoothFiniteBoundaryLocalization ℓ)
    (henselian : HenselianFiniteEtaleEquivalence) (cyclic : ∀ r : ℕ+, FiniteCyclicAffineTorsorRealization ℓ r)
    (comparison : ∀ r : ℕ+, SignedFiniteAdicTorsorComparison.{u,v,w} hn valued ℓ r henselian (cyclic r))
    (finite : ProperFiniteHOne ℓ) (models : SmoothProperCurveModelUniqueness)
    (hilbert : TotallyRamifiedDifferentFormula) (hurwitz : OneBranchRiemannHurwitz)
    (betti : IntegralCurveBettiGenus ℓ) (cover : Katz.CoverCharacter.ProperSupportFibreTheorem E ℓ)
    (tame : FiniteTamePowerFilling) (subgroup : PointedPowerCoverSubgroup)
    (frob : AffinePowerFundamentalInvariance) (openSurj : AffineOpenFundamentalSurjectivity)
    (fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace)
    (rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity) :
    originalReeGeometricImageConclusion hn ℓ hℓ pointed fourier := by
  letI := reeGoodCoefficientPrime ℓ k₀ hℓ
  letI := reeGoodCoefficientPrime ℓ L₁ hℓ
  letI (r : ℕ) : Finite (ellAdicFiniteHOne P ℓ r) :=
    finite (InfinityChart.gluedStructure n (sv : L₁) (sv).ne_zero) r
  letI : IsProper (reeResidueStructure n k₀) :=
    Katz.FiniteProperCoproduct.finiteCoproduct_proper (reeResidueComponents n k₀)
      (fun _ => Ladic.GaussianProper.structureMap) (fun _ => inferInstance)
  have coefficient : FiniteBigEtaleComparison P₀ ℓ :=
    finiteBigEtaleComparison_of_finite P₀ ℓ (fun r => finite (reeResidueStructure n k₀) r)
  have rank : OnePoleArtinSchreierCompactHOne ℓ ℚ_[ℓ] :=
    onePoleArtinSchreierCompactHOne ℓ ℚ_[ℓ] models hilbert hurwitz betti
  exact katzOriginalReeGeometricMonodromyOfProper hn ℓ hℓ pointed valued
    (signedProperOfCyclicMiedaDiagram hn valued ℓ rank henselian cyclic localization coefficient
      (fun r => (comparison r).toMieda hn valued ℓ))
    models hilbert hurwitz betti cover tame subgroup frob openSurj fourier rigidity

end Ree.RationalEquationField
