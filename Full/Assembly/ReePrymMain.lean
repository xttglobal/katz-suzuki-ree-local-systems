/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.Assembly.MainTheorem
import Full.ReeIntegration.BettiEndpoint
import ReeAlgebraicProperSpecialization
import ReeKatzDefiningFieldArithmetic
import ReePrymWeilGlobal
import ReePrymWeilFourierAction

/-! # The Ree coordinate and the Pryms of the Ree curves (paper, §1)

The version-1 statements (`katzReeDefiningFieldArithmetic`, `katzReePrym_definingField`,
`katzReePrym_fourierPolynomial`, `katzReePrym_closedNewtonLocus`) take the local comparison
`ReeLocalComparisonAt` at the completed point, whose field `nearby` was the paper's own
comparison. Here that bundle is a theorem, `reeLocalComparisonAt_proved`, from the standard
inputs of Theorem 1 and the chart constructions of `Full/ComponentModel/` (the same route as
`reeMainTheorem`). The hypotheses of the endpoints below are standard results (`HYPOTHESES.md`):

* the fifteen hypotheses of `reeMainTheorem`;
* `WardDegreeDCharacterTable` (Ward's character table), `ConnectedGeometricPointPaths`
  (Stacks 0BNB with 0BN4, 0BMV; SGA 1 V §5) and `AffineGeometricFundamentalExactness`
  (Stacks 0BTX);
* for the Pryms, the theorems on curves and abelian varieties over finite fields listed with
  each endpoint (Weil; Tate 1966; Mumford, *Prym varieties I*; Picard norm, Stacks 0BCY/0BD2).

One input of the paper is not standard: `reePrymClosedNewtonLocusMain` proves its conclusion for
every closed `Z` that contains the algebraic parameters at which the finite-field statements hold,
and taking `Z` to be the supersingular Newton locus of the paper's relative Prym is N1, the
paper's own input (`HYPOTHESES.md` §6, status B), which is not formalised.

The étale path `mark` of the version-1 Prym statements is no longer an argument: it is obtained
from `ConnectedGeometricPointPaths` on the connected scheme `actualGm n`. Paths that the
conclusions depend on (`r`) remain universally quantified, and `reeRoute_nonempty`,
`reeFourierParameterPath_nonempty` show that they exist. `HYPOTHESES.md` §6 lists every hypothesis
with its source. -/

noncomputable section

namespace Ree.RationalEquationField
open AlgebraicGeometry CategoryTheory Ladic Katz Representation Module Polynomial
open Katz.FiniteCoefficients Katz.GaussChartSpecialization Katz.PolynomialFourier
open Ree.LaurentTower Ree.DefiningField Ree.DefiningField.PrymModel Suzuki.GrossMonodromy
open MarkedWeil
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000
set_option Elab.async false
variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "T" => primeCoefficientField 3 ℓ
local notation "M" => Monoid.exponent (ReeMatrixGroup n)
local notation "Route" =>
  finiteEtaleGeometricFiber (markedPointOne n) ≅ finiteEtaleGeometricFiber (reeOriginalKummerPoint hn)
local notation "yq" =>
  reeOriginalFourierPoint (reeOriginalKummerPoint hn) ≫ reeAffineDefiningFieldProjection n
local instance : NeZero (4 * Monoid.exponent (ReeMatrixGroup n)) :=
  ⟨mul_ne_zero (by decide) Monoid.exponent_ne_zero_of_finite⟩
-- The topologies of `katzReeDefiningFieldArithmetic` (`ReeKatzDefiningFieldArithmetic.lean`).
local instance : TopologicalSpace (FiniteEtaleFundamentalGroup
    (reeOriginalFourierPoint (reeOriginalKummerPoint hn) ≫ reeAffineDefiningFieldProjection n)) :=
  fiberFunctorAutomorphismTopology (finiteEtaleGeometricFiber
    (reeOriginalFourierPoint (reeOriginalKummerPoint hn) ≫ reeAffineDefiningFieldProjection n))
local instance : TopologicalSpace (ReeMatrixGroup n) := ⊥
local instance : DiscreteTopology (ReeMatrixGroup n) := ⟨rfl⟩

/-! ## The local comparison is a theorem -/

/-- **The local comparison of the version-1 Prym statements, proved.** The bundle
`ReeLocalComparisonAt` (field `nearby`: the rational specialization on the signed charts; fields
`rank` and `openBaseChange`) at the proved Laurent completion theory, from the standard inputs of
Theorem 1. The route is that of `reeMainTheorem`: the chart image comes from the component models
(`reeCharts_of_inputs` with `reeOriginAffineInput_proved`, `reeSplitInputs_proved`), and the
rational specialization from `signedProperOfAlgebraicChartImage`. -/
theorem reeLocalComparisonAt_proved (hℓ : ℓ ≠ 3)
    (homeomorphism : Ree.ChartImage.UniversalHomeomorphismFiniteHOne ℓ)
    (properBaseChange : Suzuki.ChartImage.ProperHenselianFiniteHOne ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ) (hurwitz : OneBranchRiemannHurwitz)
    (betti : Suzuki.ProperCurveIntegralBetti ℓ)
    (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ) :
    ReeLocalComparisonAt hn Katz.laurentCompletionTheory ℓ := by
  let c := reeSignedCompletion hn Katz.laurentCompletionTheory
  let sv := signedChartCompleteUnit hn c.embed
  letI := reeGoodCoefficientPrime ℓ (LaurentTower.Constants n) hℓ
  letI := reeGoodCoefficientPrime ℓ c.L hℓ
  letI (r : ℕ) : Finite (ellAdicFiniteHOne (InfinityChart.gluedCurve n (sv : c.L) sv.ne_zero) ℓ r) :=
    finite (InfinityChart.gluedStructure n (sv : c.L) sv.ne_zero) r
  have rank : OnePoleArtinSchreierCompactHOne ℓ ℚ_[ℓ] :=
    onePoleArtinSchreierCompactHOne_ofProper ℓ ℚ_[ℓ] Full.CurveModel.smoothProperCurveModelUniqueness
      Full.Different.ree_totallyRamifiedDifferentFormula hurwitz betti
  have charts := reeCharts_of_inputs hn Katz.laurentCompletionTheory
    (reeOriginAffineInput_proved hn _) (reeSplitInputs_proved hn _)
  have image : SignedAlgebraicChartImage hn Katz.laurentCompletionTheory ℓ :=
    signedAlgebraicChartImage_of_charts hn Katz.laurentCompletionTheory ℓ homeomorphism
      ((properHenselianFiniteHOne_ree_iff_suzuki ℓ).mpr properBaseChange) gabber charts.1 charts.2
  exact reeLocalComparisonFromProper_properBetti hn ℓ Katz.laurentCompletionTheory
    (signedProperOfAlgebraicChartImage hn Katz.laurentCompletionTheory ℓ rank torsors gabber image)
    Full.CurveModel.smoothProperCurveModelUniqueness Full.Different.ree_totallyRamifiedDifferentFormula
    hurwitz betti cover

/-! ## Étale paths -/

instance actualGm_connectedSpace : ConnectedSpace (actualGm n) :=
  inferInstanceAs (ConnectedSpace (PrimeSpectrum (LaurentPolynomial (LaurentTower.Constants n))))

/-- The marked route exists (`ConnectedGeometricPointPaths`: Stacks 0BNB with 0BN4, 0BMV; on the
connected `actualGm n`). -/
theorem reeRoute_nonempty (paths : ConnectedGeometricPointPaths) : Nonempty Route :=
  paths (markedPointOne n) (reeOriginalKummerPoint hn)

/-- A path from a geometric Fourier parameter to the base point exists. -/
theorem reeFourierParameterPath_nonempty (paths : ConnectedGeometricPointPaths)
    (b : LaurentTower.Constants n) :
    Nonempty (finiteEtaleGeometricFiber (geometricFourierParameter (n := n) b) ≅
      finiteEtaleGeometricFiber yq) := by
  letI : ConnectedSpace (Spec (.of (Polynomial (FieldOf n)))) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (Polynomial (FieldOf n))))
  exact paths _ _

/-! ## The endpoints -/

open scoped Ladic in
/-- **§1, the Ree coordinate.** Over the defining field, the normalized Fourier stalk is the
pullback of Gross's system: the arithmetic image is `Ree(q)`, the arithmetic Frobenius at the mark
maps to the marked deck element, and the normalized arithmetic action is the degree-`D`
representation composed with the arithmetic monodromy map `B`. Hypotheses: those of
`reeMainTheorem`, Ward's table, étale paths and the geometric fundamental exact sequence. The
route `r` is any étale path from the mark (`reeRoute_nonempty`). -/
theorem reeDefiningFieldArithmeticMain (hℓ : ℓ ≠ 3)
    (canonical : Katz.FullLisse.CanonicalPointedRealization ℓ T)
    (homeomorphism : Ree.ChartImage.UniversalHomeomorphismFiniteHOne ℓ)
    (properBaseChange : Suzuki.ChartImage.ProperHenselianFiniteHOne ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ) (hurwitz : OneBranchRiemannHurwitz)
    (betti : Suzuki.ProperCurveIntegralBetti ℓ)
    (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ)
    (tame : FiniteTamePowerFilling) (regular : ConnectedRegularCoverSubgroup)
    (invariance : FrobeniusFactorEtaleInvariance) (normal : NormalOpenFundamentalSurjectivity)
    (fourier : PolynomialFourierRankTrace) (rigidity : QuadraticPolynomialPhysicalRigidity)
    (ward : WardDegreeDCharacterTable) (paths : ConnectedGeometricPointPaths)
    (sequence : AffineGeometricFundamentalExactness) (r : Route) :
    letI := reeGoodCoefficientPrime ℓ (LaurentTower.Constants n) hℓ
    let std := Katz.FullLisse.pointedLisseFunctorialityOfCanonical canonical
    let χ := (definingWeilCharacter ℓ n hℓ).comp
      ((fourierDefiningFieldDegree hn r).toMulEquiv.toMonoidHom.comp
        (finiteEtaleBaseChangeFundamentalGroupMap (reeAffineStructureMap n)
          (reeOriginalFourierPoint (reeOriginalKummerPoint hn) ≫ reeAffineDefiningFieldProjection n)))
    let lisseQ := (katzPolynomialFourier_rank_trace (n := n) ℓ fourier hℓ).1
    ∃ B : FiniteEtaleFundamentalGroup
          (reeOriginalFourierPoint (reeOriginalKummerPoint hn) ≫ reeAffineDefiningFieldProjection n) →*
        ReeMatrixGroup n,
      Continuous B ∧ Function.Surjective B ∧
      (B.comp (finiteEtaleBaseChangeFundamentalGroupMap (reeAffineDefiningFieldProjection n)
          (reeOriginalFourierPoint (reeOriginalKummerPoint hn)))).comp
          (reeOriginalFourierFundamentalMap (reeOriginalKummerPoint hn)) =
        (reeFreeGeometricMonodromy n).comp (reeMarkedKummerFundamentalMap hn (reeOriginalKummerPoint hn)
          (reeMarkedKummer_point_exists hn).choose_spec) ∧
      B (markedArithmeticFrobenius hn r) = markedArithmeticDeck hn r ∧
      Nonempty (Representation.Equiv (normalizedDefiningFieldAction hn ℓ std
        (fourierDefiningEllUnit (n := n) ℓ hℓ) lisseQ χ)
        ((matrixRepresentation (matrixDegreeDRep (E := AlgebraicClosure T) n)).comp B)) := by
  letI := reeGoodCoefficientPrime ℓ (LaurentTower.Constants n) hℓ
  exact katzReeDefiningFieldArithmetic hn ℓ (Katz.FullLisse.pointedLisseFunctorialityOfCanonical canonical)
    hℓ Katz.laurentCompletionTheory
    (reeLocalComparisonAt_proved hn ℓ hℓ homeomorphism properBaseChange torsors gabber finite hurwitz
      betti cover)
    tame (Katz.FullFundamental.pointedPowerCoverSubgroup_of_connectedRegular regular)
    (Katz.FullFundamental.affinePowerFundamentalInvariance_of_frobeniusFactor invariance)
    (Katz.FullFundamental.affineOpenFundamentalSurjectivity_of_normalOpen normal)
    fourier ward rigidity r paths sequence

include hn in
/-- **§1, Pryms of the Ree curves, over the defining field.** For `t ∈ k`, `#k = q^m`, the Prym of
the double cover `y³ − y = f(x²) + t x² → y³ − y = f(z) + t z` exists, has dimension `D`,
`#source − #target = −2D q^{2mM}` over the degree-`4M` extension, after that extension it is
isogenous to a power of some supersingular elliptic curve (`supersingularEllipticPowerAfter`;
that the curve can be taken to be `y² = x³ − x` is not formalised), and Frobenius to the `4M` is
the scalar `q^{2mM}` on its Tate module. Hypotheses: those of `reeMainTheorem`, Ward's table, étale
paths, the fundamental exact sequence, and Weil, Prym representability (Mumford), the
Picard–Tate–Weil comparison, Tate-module rank and Tate's isogeny theorem. -/
theorem reePrymDefiningFieldMain (hℓ : ℓ ≠ 3)
    (canonical : Katz.FullLisse.CanonicalPointedRealization ℓ T)
    (homeomorphism : Ree.ChartImage.UniversalHomeomorphismFiniteHOne ℓ)
    (properBaseChange : Suzuki.ChartImage.ProperHenselianFiniteHOne ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ) (hurwitz : OneBranchRiemannHurwitz)
    (betti : Suzuki.ProperCurveIntegralBetti ℓ)
    (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ)
    (tame : FiniteTamePowerFilling) (regular : ConnectedRegularCoverSubgroup)
    (invariance : FrobeniusFactorEtaleInvariance) (normal : NormalOpenFundamentalSurjectivity)
    (fourier : PolynomialFourierRankTrace) (rigidity : QuadraticPolynomialPhysicalRigidity)
    (ward : WardDegreeDCharacterTable) (paths : ConnectedGeometricPointPaths)
    (sequence : AffineGeometricFundamentalExactness)
    (weil : WeilRationalCurveTheorem) (representable : CurvePrymRepresentability)
    (comp : PicardTateWeilComparison) (rank : AbelianVarietyTateRank)
    (tate : TateScalarIsogenyTheorem)
    {k : Type} [Field k] [CharP k 3] [Fintype k] [Algebra (FieldOf n) k]
    (m : ℕ) (card : Fintype.card k = q n^m) (t : k) :
    let f := prymPhase n t
    let K := FiniteField.Extension k 3 (4*M)
    Nonempty (cubicPrymPresentation f) ∧
    ((Nat.card (relativeCompactPoints k K (f.comp (X^2))) : ℂ) - Nat.card (relativeCompactPoints k K f) =
      -2*(D n : ℂ)*(q n : ℂ)^(2*m*M)) ∧
    ∀ P : cubicPrymPresentation f, P.prym.dimension = D n ∧ supersingularEllipticPowerAfter P.prym (4*M) ∧
      (abelianTateFrobenius ℓ P.prym)^(4*M) =
        ((q n : TateField ℓ)^(2*m*M)) • (1 : End (TateField ℓ) (abelianTate ℓ P.prym)) := by
  letI := reeGoodCoefficientPrime ℓ (LaurentTower.Constants n) hℓ
  exact katzReePrym_definingField hn ℓ (Katz.FullLisse.pointedLisseFunctorialityOfCanonical canonical)
    hℓ Katz.laurentCompletionTheory
    (reeLocalComparisonAt_proved hn ℓ hℓ homeomorphism properBaseChange torsors gabber finite hurwitz
      betti cover)
    tame (Katz.FullFundamental.pointedPowerCoverSubgroup_of_connectedRegular regular)
    (Katz.FullFundamental.affinePowerFundamentalInvariance_of_frobeniusFactor invariance)
    (Katz.FullFundamental.affineOpenFundamentalSurjectivity_of_normalOpen normal)
    fourier ward rigidity (reeRoute_nonempty hn paths).some paths sequence
    Full.Different.ree_totallyRamifiedDifferentFormula hurwitz weil representable comp rank tate m card t

/-- **§1, the Prym Frobenius polynomial.** For `t ∈ k`, `#k = q^m`, and `F` the Frobenius of the
closed parameter acting on the normalized Fourier stalk (transported along any path `r`, which
exists by `reeFourierParameterPath_nonempty`), the Prym's Frobenius polynomial, mapped into the
coefficient field by any `j`, is the characteristic polynomial of `F ⊕ (−1)^m F`. Hypotheses: those
of `reeMainTheorem`, Ward's table, étale paths, the fundamental exact sequence, Weil's theorem,
the Picard norm and the Picard–Tate–Weil comparison. -/
theorem reePrymFourierPolynomialMain (hℓ : ℓ ≠ 3)
    (canonical : Katz.FullLisse.CanonicalPointedRealization ℓ T)
    (homeomorphism : Ree.ChartImage.UniversalHomeomorphismFiniteHOne ℓ)
    (properBaseChange : Suzuki.ChartImage.ProperHenselianFiniteHOne ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ) (hurwitz : OneBranchRiemannHurwitz)
    (betti : Suzuki.ProperCurveIntegralBetti ℓ)
    (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ)
    (tame : FiniteTamePowerFilling) (regular : ConnectedRegularCoverSubgroup)
    (invariance : FrobeniusFactorEtaleInvariance) (normal : NormalOpenFundamentalSurjectivity)
    (fourier : PolynomialFourierRankTrace) (rigidity : QuadraticPolynomialPhysicalRigidity)
    (ward : WardDegreeDCharacterTable) (paths : ConnectedGeometricPointPaths)
    (sequence : AffineGeometricFundamentalExactness)
    (weil : WeilRationalCurveTheorem) (norm : CurvePicardNormTheorem)
    (comp : PicardTateWeilComparison) (j : WeilField →+* AlgebraicClosure T)
    {k : Type} [Field k] [CharP k 3] [Fintype k] [Algebra (FieldOf n) k]
    [Algebra k (LaurentTower.Constants n)] [IsScalarTower (FieldOf n) k (LaurentTower.Constants n)]
    (m : ℕ) (card : Fintype.card k = q n^m) (t : k)
    (r : finiteEtaleGeometricFiber (geometricFourierParameter (algebraMap k (LaurentTower.Constants n) t)) ≅
      finiteEtaleGeometricFiber yq) :
    letI := reeGoodCoefficientPrime ℓ (LaurentTower.Constants n) hℓ
    let std := Katz.FullLisse.pointedLisseFunctorialityOfCanonical canonical
    let b := algebraMap k (LaurentTower.Constants n) t
    let fixed : b^(q n^m) = b := by rw [← map_pow,← card,FiniteField.pow_card]
    let F := definingFieldFourierAction hn ℓ std (fourierDefiningEllUnit (n := n) ℓ hℓ)
      (katzPolynomialFourier_rank_trace (n := n) ℓ fourier hℓ).1 (closedParameterFrobenius hn m b fixed r)
    (prymFrobeniusPolynomial n t).map j = (F.prodMap (((-1 : AlgebraicClosure T)^m) • F)).charpoly := by
  letI := reeGoodCoefficientPrime ℓ (LaurentTower.Constants n) hℓ
  exact katzReePrym_fourierPolynomial hn ℓ (Katz.FullLisse.pointedLisseFunctorialityOfCanonical canonical)
    hℓ Katz.laurentCompletionTheory
    (reeLocalComparisonAt_proved hn ℓ hℓ homeomorphism properBaseChange torsors gabber finite hurwitz
      betti cover)
    tame (Katz.FullFundamental.pointedPowerCoverSubgroup_of_connectedRegular regular)
    (Katz.FullFundamental.affinePowerFundamentalInvariance_of_frobeniusFactor invariance)
    (Katz.FullFundamental.affineOpenFundamentalSurjectivity_of_normalOpen normal)
    fourier ward rigidity (reeRoute_nonempty hn paths).some paths sequence weil norm comp j m card t r

include hn in
/-- **§1, every geometric Prym fibre has slope 1/2.** Let `Z` be a closed subset of the parameter
line over `𝔽_q` that contains every algebraic parameter at which the finite-field Prym conclusions
hold (`geometricPrymRealization`). Then `Z` contains the point of every parameter in every field
extension, including the generic point.

The paper applies this to `Z` = the supersingular Newton locus of the relative Prym. That `Z` is
closed is Grothendieck–Katz (standard). That it contains those parameters needs the relative Prym
of the paper's compactified family (its fibre at a closed point is the Prym of the fibre curve,
and over a finite field the slopes are the valuations of the Frobenius eigenvalues); that family
computation is the paper's own. This is N1 in `HYPOTHESES.md` §6 (status B), not formalised:
Mathlib has no relative Picard schemes, abelian schemes over a base or Newton polygons in which to
state it. -/
theorem reePrymClosedNewtonLocusMain (hℓ : ℓ ≠ 3)
    (canonical : Katz.FullLisse.CanonicalPointedRealization ℓ T)
    (homeomorphism : Ree.ChartImage.UniversalHomeomorphismFiniteHOne ℓ)
    (properBaseChange : Suzuki.ChartImage.ProperHenselianFiniteHOne ℓ)
    (torsors : FiniteHOneTorsorRepresentation ℓ) (gabber : AffineHenselianFiniteHOne ℓ)
    (finite : ProperFiniteHOne ℓ) (hurwitz : OneBranchRiemannHurwitz)
    (betti : Suzuki.ProperCurveIntegralBetti ℓ)
    (cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ)
    (tame : FiniteTamePowerFilling) (regular : ConnectedRegularCoverSubgroup)
    (invariance : FrobeniusFactorEtaleInvariance) (normal : NormalOpenFundamentalSurjectivity)
    (fourier : PolynomialFourierRankTrace) (rigidity : QuadraticPolynomialPhysicalRigidity)
    (ward : WardDegreeDCharacterTable) (paths : ConnectedGeometricPointPaths)
    (sequence : AffineGeometricFundamentalExactness)
    (weil : WeilRationalCurveTheorem) (representable : CurvePrymRepresentability)
    (comp : PicardTateWeilComparison) (rank : AbelianVarietyTateRank)
    (tate : TateScalarIsogenyTheorem)
    (Z : Set (PrimeSpectrum (FieldOf n)[X])) (closed : IsClosed Z)
    (fiber : ∀ t : AlgebraicClosure (FieldOf n), geometricPrymRealization n ℓ t →
      prymParameterPoint (FieldOf n) t ∈ Z)
    {Ω : Type} [Field Ω] [Algebra (FieldOf n) Ω] (t : Ω) :
    prymParameterPoint (FieldOf n) t ∈ Z := by
  letI := reeGoodCoefficientPrime ℓ (LaurentTower.Constants n) hℓ
  exact katzReePrym_closedNewtonLocus hn ℓ (Katz.FullLisse.pointedLisseFunctorialityOfCanonical canonical)
    hℓ Katz.laurentCompletionTheory
    (reeLocalComparisonAt_proved hn ℓ hℓ homeomorphism properBaseChange torsors gabber finite hurwitz
      betti cover)
    tame (Katz.FullFundamental.pointedPowerCoverSubgroup_of_connectedRegular regular)
    (Katz.FullFundamental.affinePowerFundamentalInvariance_of_frobeniusFactor invariance)
    (Katz.FullFundamental.affineOpenFundamentalSurjectivity_of_normalOpen normal)
    fourier ward rigidity (reeRoute_nonempty hn paths).some paths sequence
    Full.Different.ree_totallyRamifiedDifferentFormula hurwitz weil representable comp rank tate
    Z closed fiber t

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.reeLocalComparisonAt_proved
#print axioms Ree.RationalEquationField.reeDefiningFieldArithmeticMain
#print axioms Ree.RationalEquationField.reePrymDefiningFieldMain
#print axioms Ree.RationalEquationField.reePrymFourierPolynomialMain
#print axioms Ree.RationalEquationField.reePrymClosedNewtonLocusMain
