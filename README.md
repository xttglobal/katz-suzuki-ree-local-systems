# The Suzuki and Ree groups as geometric monodromy groups of Katz's local systems

Paper: *The Suzuki and Ree groups as geometric monodromy groups of Katz's local systems* ([doi:10.5281/zenodo.24711683](https://doi.org/10.5281/zenodo.24711683)).

Julius Chandler, XTT. The results, proofs and Lean formalisation in the paper and in this repository were produced by AI systems in research directed by the author at XTT.

Lean 4 formalisation for the paper of this title. For every `n ≥ 1`, Lean derives the geometric
monodromy groups `Sz(2^(2n+1))` and `Ree(3^(2n+1))` of Katz's original affine Fourier sheaves from
explicitly stated standard results and from one comparison that is not yet formalised, the
nearby-cycles comparison on the chart models, stated once for each family (see Scope), and it proves
Theorem 2, the defining-field Ree trace formula and its frequency table, outright.

## Build

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

`lake build` compiles the 3,469 modules of this library on top of Mathlib; expect an hour or more on
six cores. `Axioms.lean` is not part of the default target; it imports the root module
`KatzSuzukiRee`, which imports the modules of all results below, and prints the axioms used by each
of their declarations. To replay every module's proofs in the Lean kernel after the build, run

```sh
find . -path ./.lake -prune -o -name Axioms.lean -prune -o -name '*.lean' -print | sed 's#^\./##; s#\.lean$##' | awk -F/ '{n=""; for(i=1;i<=NF;i++){p=$i; if(p ~ / /) p="«" p "»"; n=(i==1?p:n "." p)} print n}' | xargs -d '\n' -n 100 lake env leanchecker -v
```

`PATCHES.md` lists the source adaptations that let the characteristic-two and characteristic-three
modules compile together. `VERIFY.md` records the build, the axiom check and the kernel replay.

## Results

| Result in the paper | Lean declaration | File |
|---|---|---|
| Theorem 1, characteristic two: the image is `Sz(q)` | `Suzuki.GrossMonodromy.katzSuzukiAffineImageFromProperSupport` | `SuzukiKatzAffineProperSupportEndpoint.lean` |
| Theorem 1, characteristic three: the image is `Ree(q)` | `Ree.RationalEquationField.katzOriginalReeGeometricMonodromyOfAdicTorsorsAndEtaleExcision` | `ReeGeometricMonodromyFromEtaleBoundary.lean` |
| §1, Pryms of the Ree curves: the Frobenius polynomial is that of `F_t ⊕ (-1)^m F_t` | `Ree.RationalEquationField.katzReePrym_fourierPolynomial` | `ReePrymWeilFourierAction.lean` |
| §1, Pryms of the Ree curves: dimension `D`, point count, Frobenius power, isogeny with `E^D` | `Ree.RationalEquationField.katzReePrym_definingField` | `ReePrymWeilGlobal.lean` |
| §1, every geometric Prym fiber has slope 1/2 | `Ree.RationalEquationField.katzReePrym_closedNewtonLocus` | `ReePrymWeilGlobal.lean` |
| Theorem 2, pointwise formula `T(t) = #{y : y^2 + y^(3h) = 1 - t} - 1` | `Ree.DefiningField.katz_ree_trace` | `ReeTrace.lean` |
| Theorem 2, table of frequencies | `Ree.DefiningField.definingField_table` | `ReeTable.lean` |
| §2, why rounding is exact | `Ree.DefiningField.rounded_definingField_traceFrequency` | `ReeTraceRounding.lean` |
| §2, restriction to subfields | `Ree.DefiningField.subfield_table` | `ReeSubfieldTraces.lean` |

## Contents

The sources are the import closure of the modules above: the top-level modules of the Katz
development, the `Ladic`, `Ree` and `Suzuki` library modules they use, and two upstream Apache-2.0
libraries, `FormalSchemes` (LANA Project, formal-schemes, commit
`e58ecf04554f14c8d1cc2753136f9d785525df5a`) and `Adic spaces` (C. Birkbeck's Adic Spaces in AINTLIB,
commit `21a80320079cafe776db1bc51e427f1fe36099a8`). The upstream files are unmodified and keep their
own headers. AINTLIB had no licence file at the pinned commit; `Adic spaces/LICENSE` is the Apache-2.0
licence that upstream added later (commit `1c1c746`, 31 July 2026). `Ladic/LargeSetSheafPullback.lean`
and `Suzuki/AdicHensel.lean` keep their Mathlib attributions. `Adic spaces/ContinuousValuations.lean`
contains one upstream `sorry` (`Valuation.isContinuous_iff_setOf_ge_isOpen`); no declaration in the
table depends on it.

Several module and declaration names carry labels:

- *Original*: Katz's original affine sheaves, their parameter line and the curves defined from them,
  as opposed to the Kummer pullbacks, descents and charts used in the proof.
- *Native*: built directly from Mathlib's sheaf cohomology (`Sheaf.H`, Ext of abelian sheaves) and
  scheme constructions, as opposed to an abstract interface.
- *Actual*: the concrete scheme, curve, torsor, chart or group constructed in the library, as
  opposed to a model or interface standing in for it.
- *Physical*: Katz's physical rigidity (*Rigid Local Systems*, Thm. 5.0.2) and its applications.
- *Source* (as a suffix): a module that proves one named input of a later step, such as a rigidity
  or ramification input or a fact about Gross's plane cover.

`supplements/` holds the paper's Supplements A–E and C1, the protocols, data and results of the two
Suzuki fourth-moment calculations, and their C++ and Python sources (see `supplements/README.md`).

## Scope

The two parts of Theorem 1 and the Prym statements are implications. Each hypothesis is a Lean
proposition passed as an explicit argument, not an axiom; a few further arguments are choices of
data, listed below. For Theorem 1, every hypothesis but one per family states a standard published
result in the library's sheaf and fundamental-group language; the remaining one is the local
comparison on the chart models, which is not yet formalised. The conclusions identify the image up
to group isomorphism and prove that its matrix points are Zariski closed; the comparison of
representations takes place inside the proof, by rigidity.

**Theorem 1, Suzuki** (`katzSuzukiAffineImageFromProperSupport`, for `ℓ ≠ 2`). Conclusion: for the
pointed realization of Katz's original affine Witt–Airy sheaf at the marked Kummer point, there is a
constant `γ` such that the image `H` satisfies `geometricMatrixPoints (D n) H = H` and `H ≃* G n`
(`Sz(q)`).

- Not yet formalised: `Katz.GaussChartSpecialization.SmoothNearbyCyclesComparison` (field `nearby` of
  `ProperSupportFourierInputs`): a realization of the compact and ordinary specialization square on
  smooth constant charts that lifts every permitted chart transition to the same diagram.
- Standard results taken as hypotheses:
  - `Suzuki.ChartInertia.IsometricAutomorphismExtension`: extension of an isometric automorphism to
    the algebraic closure and by continuity to its completion (Stacks 0BME, 09EA).
  - `Katz.CoverCharacter.ProperSupportFibreTheorem`: the degree-one proper-support stalk formula for a
    finite étale map with constant coefficient (SGA 4 XVII §5.2; Bhatt–Scholze §6.7).
  - `Suzuki.ReducedWittCompactRank`: `dim H¹_c` of the cyclic-four Witt cover from its upper jumps
    (Obus–Pries §3.2, Lemma 3.4, with the different formula and Riemann–Hurwitz).
  - `Suzuki.ProperCurveIntegralBetti`: integral Betti–genus for a smooth proper integral curve over an
    algebraically closed field.
  - `Katz.PointedLisseFunctoriality`: pointed equivalence and pullback compatibility for the étale
    fundamental group on normal affine schemes (Bhatt–Scholze 7.4; SGA 1, Exp. V).
  - `Suzuki.GrossMonodromy.CompleteValuationTheory`: unique extension of the absolute value of a
    complete discretely valued field to algebraic extensions; the completed algebraic closure.
  - `Suzuki.GrossMonodromy.LaurentKummerRamification`: ramification index of a Kummer root of a
    uniformizer, and Abhyankar's lemma (Stacks 0BRM).
  - `Suzuki.GrossMonodromy.BorelDegreeBound`: Suzuki's Borel character table has just two characters
    of degree `D`.
  - `Suzuki.GrossMonodromy.ExceptionalCharacters`: the two degree-`D` characters of `Sz(q)` and their
    distinct values on a common Borel element.
  - `Katz.WittAiry.WittAiryRank`: rank part of the Airy theorem for a polynomial Witt character (AKNOT,
    §1).
  - `Katz.WittAiry.WittAirySwan`: the pure-break theorem and integrality of Swan (AKNOT, §1; Laumon).
  - `Katz.WittAiry.WittAiryPhysicalRigidity`: physical rigidity of the Fourier transform of a rank-one
    Witt sheaf (Šuch, Prop. 7.4–7.5; Katz, *Rigid Local Systems*, Thm. 5.0.2).
  - `Suzuki.GrossMonodromy.ConnectedRegularCoverSubgroup`: the stabilizer description from the Galois
    category theorem (SGA 1 V §7; Stacks 0BND).
  - `Suzuki.GrossMonodromy.FrobeniusFactorEtaleInvariance`: topological invariance of the étale site
    for integral surjective radicial morphisms (Stacks 0BAM, 04DY).
  - `Suzuki.GrossMonodromy.NormalOpenFundamentalSurjectivity`: a dense open of a normal affine scheme
    induces a surjection on fundamental groups (SGA 1 IX; Stacks §58.11).
  - `Suzuki.GrossMonodromy.AffineBoundaryInertiaGeneration`: Stacks 0BTD on the normal affine line with
    one point removed.
- Data: a valued closure `C : GeometricValuedClosure (grossBaseValue n)` (the completion of an
  algebraic closure) and a marked Kummer torsor `K : ClosureKummerMark n C`.

**Theorem 1, Ree** (`katzOriginalReeGeometricMonodromyOfAdicTorsorsAndEtaleExcision`, for `ℓ ≠ 3`).
Conclusion (`originalReeGeometricImageConclusion`): for the pointed realization of Katz's original
affine Fourier sheaf at the marked Kummer point, scalar-extended to the algebraic closure of the
coefficient field, the image `H` satisfies `closure points = points` and `H ≃* ReeMatrixGroup n`.

- Not yet formalised: `Ree.RationalEquationField.SignedFiniteAdicTorsorComparison` (argument
  `comparison`, one for each torsion level `r`): the finite adic comparison on the signed charts,
  that is, Huber and Hansen comparison, ordinary smooth specialization and its action on finite covers,
  and the compact transfer identity in Mieda's proof of Theorem 2.8. Lean derives from it the
  simultaneous lift, equivariance and the rational specialization
  (`SignedProperRationalSpecialization`).
- Standard results taken as hypotheses:
  - `Katz.LaurentCompletionTheory`: existence and uniqueness of the extended absolute value and
    preservation of residue for the standard completion.
  - `Katz.PointedLisseFunctoriality`: as above.
  - `Katz.AnalyticSite.EtaleFinitePointOpenClosedExactness`: the canonical open/closed étale sheaf
    sequence for a finite disjoint closed boundary (Stacks 095L).
  - `Katz.GaussChartSpecialization.HenselianFiniteEtaleEquivalence`: equivalence of finite étale
    algebras under Henselian reduction (Stacks 09ZL).
  - `Katz.GaussChartSpecialization.FiniteCyclicAffineTorsorRealization`: the finite-torsor
    interpretation of `H¹` on affine schemes (Stacks 03AG, 03RV, 099R).
  - `Katz.FiniteCoefficients.ProperFiniteHOne`: finiteness of proper cohomology with finite constant
    coefficients (Stacks 0GL0, 099R).
  - `Ree.DefiningField.PrymModel.SmoothProperCurveModelUniqueness`: a dense affine model common to two
    nonsingular proper curves extends uniquely.
  - `Ree.DefiningField.PrymModel.TotallyRamifiedDifferentFormula`: Hilbert's different formula at a
    totally ramified Galois place (Serre, *Local Fields*, IV §1, Prop. 4).
  - `Ree.DefiningField.PrymModel.OneBranchRiemannHurwitz`: Riemann–Hurwitz for a cover étale over the
    affine line with a single rational place over infinity.
  - `Ree.DefiningField.PrymModel.IntegralCurveBettiGenus`: integral `H¹` of a smooth proper connected
    geometric curve is free of rank twice the genus.
  - `Katz.CoverCharacter.ProperSupportFibreTheorem`: as above.
  - `Katz.FiniteTamePowerFilling`: the tame form of Abhyankar's lemma and SGA 1's finite-cover
    equivalence.
  - `Katz.PointedPowerCoverSubgroup`: pullback along the degree-`m` power cover embeds its fundamental
    group as the kernel of a deck map to `μ_m`.
  - `Katz.AffinePowerFundamentalInvariance`: relative Frobenius of the affine line is a universal
    homeomorphism with the same geometric étale category.
  - `Katz.AffineOpenFundamentalSurjectivity`: a connected finite étale cover of the affine line stays
    connected over the multiplicative open.
  - `Katz.PolynomialFourier.PolynomialFourierRankTrace`: the polynomial Fourier rank and trace theorem
    in characteristic three (Katz–Rojas-León–Tiep, §1).
  - `Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity`: physical rigidity for the
    quadratic-twisted polynomial Fourier sheaf against any finite competitor (Katz, *Rigid Local
    Systems*, Thm. 5.0.2).

**Pryms of the Ree curves** (`katzReePrym_fourierPolynomial`, `katzReePrym_definingField`,
`katzReePrym_closedNewtonLocus`). These use the signed comparison over the defining field: Katz's Ree sheaf, twisted by a constant, is
the pullback of Gross's system by `τ_G = -t^e` (the paper, §1, "The Ree coordinate").
Their local input is the bundle `Ree.RationalEquationField.ReeLocalComparisonAt` ("local hypotheses
at the one completed point"). Its field `nearby` is the comparison not yet formalised: either
`SmoothNearbyCyclesComparison` or `Ree.RationalEquationField.SignedProperRationalSpecialization`, the
latter being what the Ree route of Theorem 1 derives from `SignedFiniteAdicTorsorComparison`. Its
other fields, `Ree.LaurentTower.OnePoleArtinSchreierCompactHOne` (compact `H¹` of a one-pole
Artin–Schreier curve) and `ProperSupportFibreTheorem`, are standard. The other hypotheses are
standard results. All three statements take `PointedLisseFunctoriality`, `LaurentCompletionTheory`,
`FiniteTamePowerFilling`, `PointedPowerCoverSubgroup`, `AffinePowerFundamentalInvariance`,
`AffineOpenFundamentalSurjectivity`, `PolynomialFourierRankTrace` and
`QuadraticPolynomialPhysicalRigidity` as above, together with
`Ree.RationalEquationField.WardDegreeDCharacterTable` (Ward's character table),
`Katz.ConnectedGeometricPointPaths` (étale paths, SGA 1 V, Thm. 4.1) and
`Katz.AffineGeometricFundamentalExactness` (middle exactness of the geometric fundamental sequence).
`katzReePrym_fourierPolynomial` adds `Ree.DefiningField.PrymModel.WeilRationalCurveTheorem` (Weil's
theorem for curves), `Ree.DefiningField.PrymModel.CurvePicardNormTheorem` (norm on Picard groups,
Stacks 0BCX, 0BD2) and `Ree.DefiningField.PrymModel.PicardTateWeilComparison` (Weil; Tate 1966).
The other two add `WeilRationalCurveTheorem`, `PicardTateWeilComparison`,
`TotallyRamifiedDifferentFormula`, `OneBranchRiemannHurwitz`,
`Ree.DefiningField.PrymModel.CurvePrymRepresentability` (Picard varieties and the Prym, Mumford
§§1–3), `Ree.DefiningField.PrymModel.AbelianVarietyTateRank` (Tate module of rank `2g`) and
`Ree.DefiningField.PrymModel.TateScalarIsogenyTheorem` (Tate 1966, Thm. 2). An étale path `mark`
between two geometric points, and in `katzReePrym_fourierPolynomial` an embedding of the Weil
coefficient field and a path to the Fourier parameter, are data. `katzReePrym_closedNewtonLocus` also
takes a closed set `Z` of the parameter line that contains every algebraic parameter at which the
finite-field Prym conclusions hold, and proves that `Z` contains the point of every parameter in
every field extension, including the generic point. That the supersingular Newton locus of the
relative Prym is such a set (Grothendieck–Katz closedness and the fiber identification for the
relative Jacobian) is the paper's written argument, not formalised.

**Theorem 2 and §2** are proved outright for the explicit exponential sum over any finite field of
the stated cardinality, with no geometric hypothesis. Its identification with a stalk Frobenius trace
(the Fourier trace formula) is not formalised. The written stable-reduction and semistable-filtration
arguments of §1 are not formalised as such: the formal proofs use the chart constructions and the
comparison inputs above instead. The fourth-moment calculations of Supplements A and B are computer
calculations, not Lean proofs.

## Versions

- Lean toolchain: `leanprover/lean4:v4.32.0`
- mathlib: commit `81a5d257c8e410db227a6665ed08f64fea08e997`

## Licence

Apache 2.0; see `LICENSE`. The upstream libraries `FormalSchemes` and `Adic spaces` keep their own headers and licences (see Contents).
