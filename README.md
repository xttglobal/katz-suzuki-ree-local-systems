# The Suzuki and Ree groups as geometric monodromy groups of Katz's local systems

Paper: *The Suzuki and Ree groups as geometric monodromy groups of Katz's local systems* ([doi:10.5281/zenodo.24711682](https://doi.org/10.5281/zenodo.24711682), all versions).

Julius Chandler, XTT. The results, proofs and Lean formalisation in the paper and in this repository were produced by AI systems in research directed by the author at XTT.

Lean 4 formalisation for the paper of this title, version 2. For every `n ≥ 1`, Lean proves that the
geometric monodromy groups of Katz's original affine Fourier sheaves are `Sz(2^(2n+1))` and
`Ree(3^(2n+1))` (Theorem 1). The proof takes 23 standard results from the literature as explicit
hypotheses, listed with their sources in `HYPOTHESES.md`; none of them is specific to the paper.
From standard results Lean also proves the Ree coordinate of §1 (the arithmetic comparison over
`𝔽_q`, with arithmetic image `Ree(q)`), the statements on the Pryms of the Ree curves over finite
fields, and Theorem 2 read as a Frobenius trace on Katz's sheaf. Theorem 2 for the exponential sums,
its frequency table, the rounding rule and the subfield statement are proved outright, with no
hypothesis.

Not formalised:

- the passage from closed fibres to the generic fibre in "every geometric Prym fibre has slope 1/2"
  (N1 in `HYPOTHESES.md` §6). It uses the paper's relative Prym family. Lean proves the statement at
  every closed fibre.
- that the supersingular elliptic curve in the Prym isogeny can be taken to be `y² = x³ − x` (Tate's
  Thm 1). Lean proves isogeny with a power of some supersingular elliptic curve.
- the comparison through which the cited étale results are read in the library's pro-étale
  cohomology (Bhatt–Scholze, Cor. 5.1.6; Stacks 099W), including independence of the cutoff and
  compatibility of `ε⁻¹` with pullback (`HYPOTHESES.md` §0). It is not a separate hypothesis.

## Changes from version 1

Version 1 (dated 28 November 2026, released 1 December 2026, tag `v1.0.0`) derived Theorem 1 from
standard results together with one comparison per family that is the paper's own and was not
formalised: `SmoothNearbyCyclesComparison` for Suzuki and `SignedFiniteAdicTorsorComparison` for Ree,
the nearby-cycles comparison on the chart models. The Prym statements took the same comparison
through `ReeLocalComparisonAt`. Version 2:

- removes both comparisons. For each component of the reduction, an explicit model over the
  valuation ring of a complete algebraically closed field is constructed and proved proper in Lean,
  and the charts of the generic curve are mapped into these models (`Full/ComponentModel/`). The
  cohomological inputs that remain are standard. New endpoints: `reeMainTheorem` and
  `suzukiMainTheorem`.
- proves `ReeLocalComparisonAt` (`reeLocalComparisonAt_proved`) and gives new endpoints for the rest of
  §1 and for Theorem 2 as a stalk trace.
- proves seven standard hypotheses of version 1, or every use of them, derives four more from
  hypotheses shared with the other family, and replaces `PointedLisseFunctoriality` by
  `CanonicalPointedRealization`, which is equivalent to it as an existence statement.
- checks the sign convention of the trace-formula hypothesis against the library's own
  Artin–Schreier sheaf (`stalkFrobenius_trace_eq`).
- corrects citations in module docstrings (comment-only; `HYPOTHESES.md` §5) and adds two
  independent checks to `supplements/`.
- corrects two overstatements in the version-1 descriptions. The version-1 README listed "isogeny
  with `E^D`" for the Pryms, which reads as the paper's curve `E : y² = x³ − x`; Lean proves isogeny
  with `E^D` for some supersingular elliptic curve `E`. The version-1 Zenodo description said that
  every hypothesis but one per family was standard; the version-1 slope-1/2 endpoint
  `katzReePrym_closedNewtonLocus` also took the N1 arguments `Z`, `closed` and `fiber`. This README
  and `HYPOTHESES.md` state both points correctly.

The version-1 modules and endpoints are otherwise unchanged and remain in the library.

## Build

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

`lake build` compiles the 3,666 modules of the libraries `KatzSuzukiRee` (version 1) and `Full`
(version 2) on top of Mathlib; expect an hour or more on
eight cores. `Axioms.lean` is not part of the default target; it
imports the root module `KatzSuzukiRee` and four `Full.Assembly` modules and prints the axioms used
by every declaration in the tables below. To replay every module's proofs in the Lean kernel after
the build, run

```sh
find . -path ./.lake -prune -o -name Axioms.lean -prune -o -name '*.lean' -print | sed 's#^\./##; s#\.lean$##' | awk -F/ '{n=""; for(i=1;i<=NF;i++){p=$i; if(p ~ / /) p="«" p "»"; n=(i==1?p:n "." p)} print n}' | xargs -d '\n' -n 100 lake env leanchecker -v
```

`PATCHES.md` lists the source adaptations that let the characteristic-two and characteristic-three
modules compile together. `VERIFY.md` records the build, the axiom check and the kernel replay.

## Results

Version 2. Every hypothesis of these declarations is listed in `HYPOTHESES.md`.

| Result in the paper | Lean declaration | File |
|---|---|---|
| Theorem 1, characteristic two: the image is `Sz(q)` | `Suzuki.GrossMonodromy.suzukiMainTheorem` | `Full/Assembly/MainTheorem.lean` |
| Theorem 1, characteristic three: the image is `Ree(q)` | `Ree.RationalEquationField.reeMainTheorem` | `Full/Assembly/MainTheorem.lean` |
| §1, the Ree coordinate: arithmetic comparison over `𝔽_q`, arithmetic image `Ree(q)` | `Ree.RationalEquationField.reeDefiningFieldArithmeticMain` | `Full/Assembly/ReePrymMain.lean` |
| §1, Pryms of the Ree curves: dimension `D`, point count, Frobenius power, isogeny with a power of a supersingular elliptic curve | `Ree.RationalEquationField.reePrymDefiningFieldMain` | `Full/Assembly/ReePrymMain.lean` |
| §1, Pryms of the Ree curves: the Frobenius polynomial is that of `F_t ⊕ (-1)^m F_t` | `Ree.RationalEquationField.reePrymFourierPolynomialMain` | `Full/Assembly/ReePrymMain.lean` |
| §1, every geometric Prym fibre has slope 1/2 (the generic fibre needs N1, see above) | `Ree.RationalEquationField.reePrymClosedNewtonLocusMain` | `Full/Assembly/ReePrymMain.lean` |
| Theorem 2 as a stalk trace: `Tr(Frob_t) = β^(2n+1) (#{y : y^2 + y^(3h) = 1 - t} - 1)` | `Ree.RationalEquationField.reeTheorem2_stalkTrace` | `Full/Assembly/ReeTheorem2Sheaf.lean` |
| Theorem 2, pointwise formula `T(t) = #{y : y^2 + y^(3h) = 1 - t} - 1` | `Ree.DefiningField.katz_ree_trace` | `ReeTrace.lean` |
| Theorem 2, table of frequencies | `Ree.DefiningField.definingField_table` | `ReeTable.lean` |
| §2, why rounding is exact | `Ree.DefiningField.rounded_definingField_traceFrequency` | `ReeTraceRounding.lean` |
| §2, restriction to subfields | `Ree.DefiningField.subfield_table` | `ReeSubfieldTraces.lean` |
| The sign convention of the trace-formula hypothesis | `ReeASFrobeniusSign.stalkFrobenius_trace_eq` | `Full/Assembly/ReeASFrobeniusSign.lean` |
| Version 1's Prym input is a theorem | `Ree.RationalEquationField.reeLocalComparisonAt_proved` | `Full/Assembly/ReePrymMain.lean` |

The two Theorem 2 rows and the two §2 rows in version-1 files are unchanged from version 1. The
version-1 endpoints below remain proved. They take the paper's comparisons as hypotheses, and their
scope is described in the README of tag `v1.0.0`.

| Result in the paper | Version-1 declaration | File |
|---|---|---|
| Theorem 1, characteristic two | `Suzuki.GrossMonodromy.katzSuzukiAffineImageFromProperSupport` | `SuzukiKatzAffineProperSupportEndpoint.lean` |
| Theorem 1, characteristic three | `Ree.RationalEquationField.katzOriginalReeGeometricMonodromyOfAdicTorsorsAndEtaleExcision` | `ReeGeometricMonodromyFromEtaleBoundary.lean` |
| §1, Prym Frobenius polynomial | `Ree.RationalEquationField.katzReePrym_fourierPolynomial` | `ReePrymWeilFourierAction.lean` |
| §1, Prym dimension, point count, Frobenius power, isogeny | `Ree.RationalEquationField.katzReePrym_definingField` | `ReePrymWeilGlobal.lean` |
| §1, slope 1/2 | `Ree.RationalEquationField.katzReePrym_closedNewtonLocus` | `ReePrymWeilGlobal.lean` |

`Full/Assembly/Theorem1.lean`, `ReeHeadline.lean` and `SuzukiHeadline.lean` are intermediate
endpoints on the way to `MainTheorem.lean`. `Theorem1.lean` takes a proper chart model for each family
as a hypothesis, and `MainTheorem.lean` replaces it by the component models.

## Contents

The version-1 sources (`KatzSuzukiRee`) are the top-level modules of the Katz development, the
`Ladic`, `Ree` and `Suzuki` library modules they use, and two upstream Apache-2.0 libraries,
`FormalSchemes` (LANA Project, formal-schemes, commit `e58ecf04554f14c8d1cc2753136f9d785525df5a`) and
`Adic spaces` (C. Birkbeck's Adic Spaces in AINTLIB, commit
`21a80320079cafe776db1bc51e427f1fe36099a8`). The upstream files are unmodified and keep their own
headers. AINTLIB had no licence file at the pinned commit; `Adic spaces/LICENSE` is the Apache-2.0
licence that upstream added later (commit `1c1c746`, 31 July 2026). `Ladic/LargeSetSheafPullback.lean`
and `Suzuki/AdicHensel.lean` keep their Mathlib attributions. `Adic spaces/ContinuousValuations.lean`
contains one upstream `sorry` (`Valuation.isContinuous_iff_setOf_ge_isOpen`); no declaration in the
tables depends on it.

`Full/` holds the version-2 modules: the component models and chart maps (`ComponentModel`,
`ChartModel`), the proofs of former hypotheses (`Mathlib`, `CurveModel`, `Different`, `Groups`,
`Etale`, `Henselian`, `Fundamental`, `Lisse`), the wiring into the version-1 routes
(`SuzukiEndpoint`, `SuzukiChartImage`, `SuzukiIntegration`, `ReeChartImage`, `ReeChartImageModel`,
`ReeIntegration`) and the endpoints (`Assembly`). The library name `Full` denotes the version-2
library; it does not mean that everything is formalised (see "Not formalised" above and Scope).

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
Suzuki fourth-moment calculations, their C++ and Python sources, and two independent checks for the
Ree family (see `supplements/README.md`).

## Scope

Theorem 1 and the statements of §1 are implications. Each hypothesis is an explicit argument of the
endpoint theorem, not an axiom: a Lean proposition or, in two cases, a structure carrying data; a
few further arguments are choices of data. `HYPOTHESES.md` lists every hypothesis of every version-2
endpoint: what it says, its source, whether it is one published statement, a special case of one, a
composite of several, or a property of a published construction, and the audit notes. The audits
were done by AI systems and do not cover every hypothesis (`HYPOTHESES.md` marks those not audited);
no human referee has reviewed them.

**Theorem 1.** Every hypothesis of `suzukiMainTheorem` and of `reeMainTheorem` is a standard result
from the literature. There are 23 distinct ones (15 for Ree, 19 for Suzuki, 11 shared): nine are
special cases of a single published statement, thirteen are composites of published results (for
each, `HYPOTHESES.md` names the results it combines), and one is a property of a published
construction (Bhatt–Scholze, R1/S1). They need ℓ-adic and étale foundations that Mathlib does not
have: proper base change, the Fourier transform, rigidity, Galois categories of schemes. Among them
are Katz, *Rigid Local Systems*, Thm 3.0.2 and Thm 5.0.2 (physical rigidity), the polynomial Fourier
rank and trace theorem of Katz–Rojas-León–Tiep, Suzuki's two characters of `Sz(q)` of degree `D`,
and the property of the Bhatt–Scholze construction that attaches a representation of `π₁` to a
lisse sheaf on its fibre functor (`CanonicalPointedRealization`, status K: a property of the
construction in Bhatt–Scholze §7.4, not a numbered theorem). `suzukiMainTheorem` also takes data
arguments `C` and `K`; Lean constructs `C` without hypotheses, and `K` (`chooseClosureKummerMark`)
from two further standard inputs, isomorphic fibre functors on a connected scheme and Kummer torsors
on `𝔾_m`, which are not hypotheses of the theorem, so the theorem is not vacuous given them
(`HYPOTHESES.md` §2).

**What replaced the paper's comparisons.**
- For each component of the reduction, an explicit model over the valuation ring of a complete
  algebraically closed field is constructed and proved proper: an Artin–Schreier model
  `W³ − W = F(Z)` over `ℙ¹` for each Ree component, and a two-level Artin–Schreier–Witt model for
  each Suzuki leaf. The closed fibre of each is the residue curve plus a unibranch cusp, and its
  normalisation is proved to be integral, universally injective and surjective. The charts of the
  generic curve are mapped into these models explicitly.
- The cohomological inputs are standard: topological invariance of étale cohomology under universal
  homeomorphisms (Stacks 03SI with 04DF), proper base change over a Henselian base (Stacks 0A5G),
  Gabber's affine analogue (Stacks 09ZI), the torsor interpretation of `H¹`, and finiteness. The
  Suzuki family also uses the surjectivity of pullback to the normalisation on `H¹`.
- Two chart identities concern this library's scalar-extension isomorphisms, which are defined by a
  cast along a phase equation; a naive kernel check of such an identity does not finish. The
  computation is done in lemmas generic in the isomorphism, and at concrete instances the tactic
  `kernel_bridge` (`Full/Mathlib/KernelBridge.lean`) moves between statements only along unapplied
  equalities. Neither changes any mathematics (`HYPOTHESES.md` §4).

**Proved in Lean and removed from the endpoints:** `LaurentCompletionTheory`,
`TotallyRamifiedDifferentFormula`, `SmoothProperCurveModelUniqueness`, `CompleteValuationTheory`,
`IsometricAutomorphismExtension`, `BorelDegreeBound` and `EtaleFinitePointOpenClosedExactness`. For
`CompleteValuationTheory`, `IsometricAutomorphismExtension` and `BorelDegreeBound`, every use is
proved; the general statements are not proved and are no longer needed. The three Ree-only
fundamental-group inputs of version 1 are now derived from the Suzuki-side
`ConnectedRegularCoverSubgroup`, `FrobeniusFactorEtaleInvariance` and
`NormalOpenFundamentalSurjectivity`, and `IntegralCurveBettiGenus` from `ProperCurveIntegralBetti`.
`HenselianFiniteEtaleEquivalence` and `FiniteCyclicAffineTorsorRealization` were used only with the
Ree comparison and left with it.

**`PointedLisseFunctoriality` replaced** by `Katz.FullLisse.CanonicalPointedRealization`. Three of
the old fields are now proved. `Katz.FullLisse.nonempty_canonical_iff` shows the two are equivalent
as existence statements, so nothing stronger is assumed.

**The rest of the paper.** The endpoints in `Full/Assembly/ReePrymMain.lean` take the hypotheses of
`reeMainTheorem` and, depending on the statement, up to eight more of the nine standard results
P1–P9 of `HYPOTHESES.md` §6: Ward's character table, étale paths, the fundamental exact sequence
(Stacks 0BTX), Weil's theorem for curves, the norm on Picard groups, the Picard–Tate–Weil comparison,
representability of the Prym, the rank of the Tate module and Tate's isogeny theorem.
`reeTheorem2_stalkTrace` takes only the polynomial Fourier rank and trace theorem. Its sign convention
is the one `stalkFrobenius_trace_eq` checks against the library's Artin–Schreier sheaf and stalk
operator.

**The generic fibre (N1).** `reePrymClosedNewtonLocusMain` takes a closed set `Z` of the parameter
line that contains every algebraic parameter at which the finite-field Prym conclusions hold, and
proves that `Z` contains the point of every parameter in every field extension, including the generic
point; the finite-field conclusions are proved at every algebraic parameter. That the supersingular
Newton locus of the paper's relative Prym is such a set is not formalised. Grothendieck–Katz
closedness is standard, but the family (smooth and proper, with the Prym summand cut out by `1 − ι`)
is the paper's own computation, and Mathlib has no relative Picard schemes, abelian schemes over a
base or Newton polygons in which to state it.

**Conventions.** The étale-cohomology citations are read in the library's pro-étale cohomology
through the comparison of Bhatt–Scholze, Cor. 5.1.6 (Stacks Tag 099W). The conclusions identify the
image up to group isomorphism and prove that its matrix points are Zariski closed; the comparison of
representations takes place inside the proof, by rigidity.

**Not formalised as such.** The written stable-reduction and semistable-filtration arguments of §1:
the formal proofs use the component models and chart maps instead. The fourth-moment calculations of
Supplements A and B are computer calculations, not Lean proofs, and are independent checks of two
Suzuki cases rather than part of any proof. The `𝔽_{27²}` remark of §2 is checked by
`supplements/src/check_ree_f729_remark.py`.

## Versions

- Lean toolchain: `leanprover/lean4:v4.32.0`
- mathlib: commit `81a5d257c8e410db227a6665ed08f64fea08e997`

## Licence

Apache 2.0; see `LICENSE`. The upstream libraries `FormalSchemes` and `Adic spaces` keep their own headers and licences (see Contents).
