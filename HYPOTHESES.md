# What the Lean proof assumes

Paper: *The Suzuki and Ree groups as geometric monodromy groups of Katz's local systems*
(all versions: doi:10.5281/zenodo.24711682). Library: this repository, version 2.

**Snapshot.** The endpoints are in `Full/Assembly/MainTheorem.lean`:

- `Ree.RationalEquationField.reeMainTheorem`
- `Suzuki.GrossMonodromy.suzukiMainTheorem`

Each table below lists exactly the hypotheses of one of these theorems. `MainTheorem.lean` ends with
`#print axioms` for both; the recorded output (`VERIFY.md`) is
`[propext, Classical.choice, Quot.sound]` for each.

The rest of the paper (the Ree coordinate, the Pryms of §1, Theorem 2 for the sheaf) has its own
endpoints in `Full/Assembly/ReePrymMain.lean` and `Full/Assembly/ReeTheorem2Sheaf.lean`; §6 lists
their additional hypotheses and the one input that is still the paper's own (N1, the generic fibre
of the Newton-locus statement).

- **Suzuki:** every hypothesis of `suzukiMainTheorem` is a standard result from the literature
  (status P, W, C or K). §2 explains why its data arguments `C` and `K` exist.
- **Ree:** every hypothesis of `reeMainTheorem` is a standard result from the literature (status P,
  W, C or K). The chart inputs R2′ (`splitGenerator`) and R2″ (`originAffine`) are proved in Lean
  (§3.1, §4).

## 0. What kind of statement Lean proves

Theorem 1 is proved for each family as an **implication**. Every hypothesis is an explicit argument
of the endpoint theorem: a Lean proposition, or in two cases a structure carrying data. No `axiom`
and no `sorry` is used on these paths. The single upstream `sorry`
(`isContinuous_iff_setOf_ge_isOpen` in `Adic spaces/ContinuousValuations.lean`) is not used.

The following conventions are shared by every hypothesis. They were checked against the definitions
in AI audits of the hypotheses (December 2026), which the audit notes below summarise; no human
referee has reviewed them.

- **Cohomology.** `H¹(X, ℤ/ℓ^r)` is `ellAdicFiniteHOne X ℓ r`, i.e. Ext¹ of the constant sheaf on
  Mathlib's small pro-étale site (Bhatt–Scholze, Def. 4.1.1).
  - Citations to étale cohomology are read through the pro-étale/étale comparison: Bhatt–Scholze,
    Cor. 5.1.6, or Stacks Lemma 61.19.6, Tag 099W. Tag 099R, cited in the version-1 docstrings,
    only constructs `ε : X_proét → X_ét`.
  - This comparison is not counted as a separate source when a status is assigned. Two standard
    facts inside it are not formalised: independence of the cutoff (see Universes) and
    compatibility of `ε⁻¹` with pullback `f⁻¹` (so that the library's pullback
    `ellAdicFiniteCohomologyPullback` matches étale pullback). Stacks 099W itself has no hypothesis
    on `X` and does not need ℓ invertible (AI audit).
- **Coefficients.** For `E/ℚ_ℓ` finite, the coefficient sheaf is `U ↦ C(U, E)` with the ℓ-adic
  topology, i.e. Bhatt–Scholze's `Ê_X`. "Lisse of rank d" means pro-étale locally free of rank d
  (Bhatt–Scholze §7.4).
- **Fundamental group.** `π₁(X, x̄)` is `Aut` of the fibre functor on finite étale `X`-schemes
  (Stacks 0BMQ ff.), with the profinite topology.
- **Universes.** Everything is stated for `Type 0` and `Scheme.{0}`. Bhatt–Scholze bound their site
  by a cardinal and Mathlib bounds it by a universe. Cohomology does not depend on the cutoff
  (Bhatt–Scholze §4.1), but that bridge is not formalised.

**Status codes**

| Code | Meaning |
|---|---|
| **P** | one published statement, equivalent to the cited one |
| **W** | a special case of one published statement (weaker than published) |
| **C** | composite: follows from several published statements, the derivation is named in the notes, and no single published statement says it |
| **K** | a property of a published *construction* that the published numbered statements do not assert |
| **B** | BLOCKED: paper-specific, no published source |

---

## 1. Ree family: `reeMainTheorem` (`Full/Assembly/MainTheorem.lean`)

**Parameters.** `n` with `hn : 1 ≤ n`, so `q = 3^(2n+1)`. A prime `ℓ` with `hℓ : ℓ ≠ 3`.
`T = primeCoefficientField 3 ℓ = ℚ_ℓ(μ₃) ⊂ ℚ̄_ℓ`.

**Conclusion.** `originalReeGeometricImageConclusion` (`ReeGeometricMonodromyFromProper.lean:25`), with
`std := Katz.FullLisse.pointedLisseFunctorialityOfCanonical canonical`. Take the representation of
`π₁` on the stalk of Katz's original affine Fourier sheaf at the marked Kummer point, realized through
`canonical` and scalar-extended to `T̄`. Its image `H` has closed set of matrix points, and
`H ≃* ReeMatrixGroup n`.

**Route.** The theorem calls `katzOriginalReeGeometricMonodromyOfCharts`
(`Full/ComponentModel/ReeAssemblyHeadline.lean`). The paper's simultaneous restriction lemma
`SignedAlgebraicChartImage` is proved from one explicit Artin–Schreier model per Gaussian component
(`reeComponentGeometryExists_of_charts`, §4), R2, R3 and R5.

| # | Lean name (file:line) | What it says | Citation | Status | Audit notes |
|---|---|---|---|---|---|
| R1 | `canonical : Katz.FullLisse.CanonicalPointedRealization ℓ T` (`Full/Lisse/Reduction.lean:60`) | **Data.** Two fields. (`realization`) For every noetherian integrally closed domain `R` with ℓ invertible, geometric point `x̄`, and lisse rank-`d` `T`-sheaf `A`, a continuous representation of `π₁(Spec R, x̄)` on `A_x̄` with a basis, such that `Aut(Ω/κ(x))` acts by pullback on the stalk (`atPoint`). (`pullbackPath`) For a morphism `g : Spec Q → Spec R` of such schemes, a finite étale path `γ`, and `B ≅ g*A`, the representation of `A` at `z` transported through `g_*` and `γ` is isomorphic to that of `B` at `x̄`. | The construction in Bhatt–Scholze §7.4: 7.4.7 `Loc_X ≃ Rep_cont(π₁^proét)` with 7.4.10 `π₁^proét = π₁^SGA1` for geometrically unibranch `X`, read on the fibre functor. Also SGA 1 V functoriality. | **K** | This is a property of the Bhatt–Scholze construction, not a numbered theorem. The published 7.4.7 and 7.4.10 assert only that *an* equivalence, resp. isomorphism, exists. They supply no action on the specific space `Γ(Spec Ω, x̄*A)`, so `realization` and `atPoint` cannot even be stated from them, and they impose no naturality: the equivalence may be composed with any autoequivalence of the representation category (for instance `ρ ↦ ρ ⊗ χ` for a continuous character `χ`), which need not preserve the forgetful functor. (Precomposing with automorphisms of `π₁` is not enough to show this, since inner automorphisms give isomorphic representations.) Agreement of the library's `pointSections` with Bhatt–Scholze's `ev_x` is also inside this item: standard, unproved. It replaces `Katz.PointedLisseFunctoriality`, whose other fields are now proved (§3), and `Katz.FullLisse.nonempty_canonical_iff` (`Full/Lisse/Converse.lean:45`) shows the two are equivalent as existence statements, so nothing stronger is assumed. At the generic points used, `atPoint` forces the action. Faithful Lean statements of Bhatt–Scholze 7.4.7 and 7.4.10 are `Katz.FullLisse.BhattScholze.Lemma_7_4_7` and `Lemma_7_4_10` (`Full/Lisse/BhattScholze.lean`); they are not hypotheses of Theorem 1. |
| R2 | `homeomorphism : Ree.ChartImage.UniversalHomeomorphismFiniteHOne ℓ` (`Full/ComponentModel/GlueComponentModel.lean`) | If `ν : X₀ → X` is integral, universally injective and surjective (a universal homeomorphism), then `ν* : H¹(X, ℤ/ℓ^r) → H¹(X₀, ℤ/ℓ^r)` is bijective. | Stacks Prop. 59.45.4, Tag 03SI (3) ("H^q(X, F) = H^q(X₀, F\|X₀)"), with Lemma 29.46.5, Tag 04DF; 099W | C | AI audit: faithful. Only surjectivity of `ν*` is used (`componentModel_of_geometry`). Shared with Suzuki (S2). |
| R3 | `properBaseChange : Suzuki.ChartImage.ProperHenselianFiniteHOne ℓ` (`Full/SuzukiChartImage/ProperModelReduction.lean:60`) | For a Henselian local ring `A`, a proper `X → Spec A` with closed fibre `X₀`, and every `r`, restriction `H¹(X, ℤ/ℓ^r) → H¹(X₀, ℤ/ℓ^r)` is bijective. | Stacks Lemma 59.85.1, Tag 0A5G (0A5F is its section) | W | Degree 1, constant coefficients. The former Ree copy is the same proposition: `properHenselianFiniteHOne_ree_iff_suzuki` (`Theorem1.lean:35`, `Iff.rfl`). |
| R4 | `torsors : Katz.FiniteCoefficients.FiniteHOneTorsorRepresentation ℓ` (`ReeFiniteHOneTorsors.lean:18`) | For every scheme `X`, every `r` and every `x ∈ H¹(X, ℤ/ℓ^r)`, there is a finite étale `Q → X` such that for every `h : W → X`, `h*x = 0` holds iff `h` lifts to `Q`. | `H¹` classifies torsors (Stacks 03AJ, section 03AG); representability by finite étale schemes (Stacks 03RV); 099W | C | Take `Q` to be the torsor of `x`. Holds for every ℓ. Not audited. |
| R5 | `gabber : AffineHenselianFiniteHOne ℓ` (`ReeChartHenselianHOne.lean:18`) | For a surjection `q : B → D` with `(B, ker q)` Henselian, `Spec(q)*` on `H¹(−, ℤ/ℓ^r)` is bijective. | Gabber, Israel J. Math. 87 (1994); Stacks 09ZI | W | Degree 1, constant coefficients. |
| R6 | `finite : ProperFiniteHOne ℓ` (`ReeGeometricMonodromyFromCharts.lean:18`) | For `P` proper over algebraically closed `L` with `ℓ ≠ char L`, `H¹(P, ℤ/ℓ^r)` is finite. | SGA 4 XIV 1.1; Stacks 0GL0 | W | Degree 1, constant coefficients. |
| R8 | `hurwitz : OneBranchRiemannHurwitz` (`ReePrymRamificationHurwitz.lean:69`) | Let `L/k(x)` be finite separable (`k` perfect, characteristic 3), étale over `𝔸¹`, with exactly one place `w` over `∞` and `f(w) = 1`. Then `2g + 2[L : k(x)] = 2 + mult_w(𝔇)`, with `g = h¹(O_X)`. | Stichtenoth Thm 3.4.13; `g = h¹(O)` (Hartshorne III) | W | Specialization of Riemann–Hurwitz. |
| R9 | `betti : Suzuki.ProperCurveIntegralBetti ℓ` (`SuzukiProperCurveBettiSource.lean:30`) | For `P` a smooth proper integral curve over algebraically closed `k` with ℓ ≠ char k, `H¹(P, ℤ_ℓ)` is free of rank `2·h¹(O_P)`. | Kummer sequence, `H¹(P, ℤ/ℓⁿ) = Pic⁰[ℓⁿ] ≅ (ℤ/ℓⁿ)^{2g}` (SGA 4½; Milne V); limit by Bhatt–Scholze 3.2.3, 5.1.6 | C | Shared with Suzuki (S6). It replaced `IntegralCurveBettiGenus` (§3). |
| R10 | `cover : Katz.CoverCharacter.ProperSupportFibreTheorem T ℓ` (`ReeCohomologyProperSupportFibre.lean:40`) | Let `j : X → P` be open and `p : P → Spec R` proper (`R` of finite type over a field), `U → X` finite étale, `b̄` a geometric point, and `k : W → Q` any compactification of `W = U_b̄`. Then `(R¹p_* j_! π_*E)_b̄ ≅ H¹(Q, k_!E)`, compatibly with deck automorphisms and point automorphisms, both acting by pullback. | SGA 4 XVII 5.1.2 (independence of compactification), 5.2.6 and 5.2.8 (proper base change for `R¹f_!`); Bhatt–Scholze 6.7.6, 6.7.7, 6.7.10; invert ℓ | C | The action directions were checked by hand: both sides act by pullback along the same maps. |
| R11 | `tame : Katz.FiniteTamePowerFilling` (`ReeTamePowerFilling.lean:40`) | Let `Y → P` be a finite `H`-Galois cover of curves over algebraically closed `k`, étale over `𝔾_m ⊂ 𝔸¹ ⊂ P`, whose stabilizers over `0` have exponent dividing `m`, with `p ∤ m`. Then its monodromy, pulled back by the `m`-th power map, factors through `π₁(𝔾_m) → π₁(𝔸¹)`. | Abhyankar (Stacks 0BRM; SGA 1 XIII 5.2); Stacks 0BTD; SGA 1 V | C | Derivation: the stabilizers over `0` are inertia groups, tame and cyclic of order dividing `m`; the `m`-th power map makes them trivial (Abhyankar); by 0BTD the kernel of `π₁(𝔾_m) → π₁(𝔸¹)` is the closed normal subgroup generated by inertia at `0`. |
| R12 | `regular : Suzuki.GrossMonodromy.ConnectedRegularCoverSubgroup` (`SuzukiGrossMonodromyKummerSubgroup.lean:29`) | Let `Y → X` be finite étale with `Y` connected, and let a finite `H` act simply transitively on the fibre at `ξ` through `z`. Then `π₁(Y, z) → π₁(X, ξ)` is injective with image `Stab(z)`. | Stacks 0BND, 03SF; SGA 1 V §6; Szamuely Ch. 5 | C | Also checked for disconnected `X`. |
| R13 | `invariance : Suzuki.GrossMonodromy.FrobeniusFactorEtaleInvariance` (`SuzukiGrossMonodromyRadicial.lean:96`) | Let `A, B` have characteristic `p`, with `f : A → B` and `g : B → A` such that `f∘g` and `g∘f` are Frobenius powers. Then `Spec f` is bijective on `π₁`. | Stacks Prop. 58.8.4, Tag 0BQN; Tag 04DZ for the universal-homeomorphism criterion | W | The former citation "0BAM" was wrong. |
| R14 | `normal : Suzuki.GrossMonodromy.NormalOpenFundamentalSurjectivity` (`SuzukiInverseKummerOpen.lean:15`) | For an integrally closed domain `R`, a domain `S` and an open immersion `Spec S → Spec R`, `π₁` maps onto `π₁`. | Stacks Tag 0BQI | W | 0BQI has no noetherian hypothesis, as needed here. |
| R15 | `fourier : Katz.PolynomialFourier.PolynomialFourierRankTrace` (`ReePolynomialFourierTheorems.lean:52`) | Let `k` be finite of characteristic 3, ℓ ≠ 3, and `f ∈ k[x]` with `deg f = D ≥ 3`, `3 ∤ D`. Then `R¹π_!(j_!(L_{χ₂}(x) ⊗ L_ψ(f(x) + tx)))` is lisse of rank `D`, and the trace of geometric Frobenius at `t ∈ k` is `−Σ_x χ₂(x) ψ(Tr(f(x) + tx))`, with `ψ = χ₃(−·)`. | Katz–Rojas-León–Tiep (Co₃ paper), §1, p. 2 | W | The opposite convention for `ψ` would make the statement false. Traced by hand: under the deck map `Y ↦ Y + d` of `Y^p − Y = c` the sections satisfy `s(y + d) = ψ(d) s(y)`, and the stalk operator, restriction along `Spec(σ⁻¹)`, sends the root `y` to `σ(y) = y + Tr c` on topological points, so the operator is geometric Frobenius and multiplies by `ψ(Tr c)`. **Machine-checked** (`Full/Assembly/ReeASFrobeniusSign.lean`, `stalkFrobenius_trace_eq`): for the library's `primeASLadicSheaf 3 ℓ c` over a finite field and the library's `pointSectionsAction` along `(krullFieldSpecIso σ).inv`, the stalk is one-dimensional and the trace is `definingAdditiveValue ℓ (Tr c)`, the convention stated here. Rank part weaker than published (KRLT/Katz need only `D ≥ 2`, `3 ∤ D`). |
| R16 | `rigidity : Katz.PolynomialFourier.QuadraticPolynomialPhysicalRigidity` (`ReePolynomialRigiditySource.lean:42`) | If a `d`-dimensional representation of a finite quotient of `π₁(𝔸¹)` agrees with the realized stalk representation of that sheaf on `I(∞)`, the two are isomorphic. | KRLT §1 (rigid, geometrically irreducible); Katz, *Rigid Local Systems*, Thm 3.0.2 (Fourier transform preserves the rigidity index), then Thm 5.0.2 (cohomologically rigid ⇒ physically rigid); theorem numbers confirmed against Patrikis, arXiv:1407.1942, §2, and Katz, Mathematika 64 (2018), p. 788 | C | Weaker than published: competitors are restricted to finite image. |

**Ree count: 15 hypotheses.** P 0. W 7 (R3, R5, R6, R8, R13, R14, R15). C 7 (R2, R4, R9, R10, R11,
R12, R16). K 1 (R1). B 0. (R7 is a theorem, §3.1.)

---

## 2. Suzuki family: `suzukiMainTheorem` (`Full/Assembly/MainTheorem.lean`)

**Parameters.** `n` with `hn : 1 ≤ n`, so `q = 2^(2n+1)`, `h = 2^n` and `D = h(q−1)`. A prime `ℓ` with
`hℓ : ℓ ≠ 2` and `[NeZero (ℓ : 𝔽̄₂)]`. `T = fourthCoefficientField ℓ = ℚ_ℓ(μ₄)`, and
`[Fintype (SuzukiField n)ˣ]`.

**Data (universally quantified).** `C : GeometricValuedClosure (grossBaseValue n)` and
`K : ClosureKummerMark n C`.
- `C` can be built without hypotheses (`Suzuki.GrossMonodromy.grossGeometricClosureOfMathlib`,
  `Full/Mathlib/GrossValuedClosure.lean:46`), but it is still an argument of the theorem.
- `K` (a path from the tame to the wild point, and a `ℤ/e`-action on the Kummer cover that is simply
  transitive on the fibre at the wild point) is constructed by
  `Suzuki.GrossMonodromy.chooseClosureKummerMark` (`SuzukiGrossClosureComparison.lean:41`) from two
  standard inputs (`SuzukiGrossMonodromyTame.lean:91, 99`): `GeometricPointPaths`, isomorphic fibre
  functors at two geometric points of a connected scheme (SGA 1 V; the case of P2, §6, with one
  algebraically closed field), and `EtalePowerTorsors`, the étale Kummer sequence (for `m`
  invertible, `ℤ/m` acts simply transitively on every geometric fibre of the `m`-th power cover of
  `𝔾_m` over an algebraically closed field). Neither is a hypothesis of `suzukiMainTheorem`, which
  takes `K` itself; given these two inputs, the theorem is not vacuous.

**Conclusion.** Let `std := pointedLisseFunctorialityOfCanonical canonical`. For the pointed
realization of Katz's original affine Witt–Airy sheaf at the marked Kummer point, there is `γ` with
image `H` such that `geometricMatrixPoints D H = H` and `H ≃* G n = Sz(q)`.

**Route.** The theorem calls `suzukiTheorem1OfComponentGeometry`
(`Full/ComponentModel/SuzukiAssemblyTheorem1.lean`) and then `katzSuzukiAffineImageFromNormalChartImage_free`
(`Full/SuzukiIntegration/Endpoint.lean`). The paper's comparison is replaced by
`SuzukiNormalChartImage`, which `suzukiNormalChartImage_of_pieces`
(`Full/ComponentModel/SuzukiAssemblyNu.lean`) derives from one explicit two-level Witt model per leaf
(§4), S2, S3 and S9. The model inputs `SuzukiNu0Properties` and `SuzukiChartsReduce` are theorems
(`suzukiNu0Properties`, `suzukiChartsReduce`; §3.1). That route then goes through
`Suzuki.OuterFourier.onePointChartImage_of_normal` (with S7) and the proved one-point
compactification.

| # | Lean name (file:line) | What it says | Citation | Status | Audit notes |
|---|---|---|---|---|---|
| S1 | `canonical : CanonicalPointedRealization ℓ T` | as R1 with `E = ℚ_ℓ(μ₄)` | as R1 | **K** | as R1 |
| S2 | `homeomorphism : Ree.ChartImage.UniversalHomeomorphismFiniteHOne ℓ` | as R2 | as R2 | C | Shared with Ree. |
| S3 | `properBaseChange : Suzuki.ChartImage.ProperHenselianFiniteHOne ℓ` | as R3 | as R3 | W | as R3 |
| S4 | `properSupport : ProperSupportFibreTheorem T ℓ` | as R10 | as R10 | C | Used only through the proved `finiteCoverCompactBaseChange`. |
| S5 | `wittRank : Suzuki.ReducedWittCompactRank ℓ T` (`SuzukiAmbientRank.lean:48`) | Let `F` be algebraically closed of characteristic 2, ℓ ≠ 2, and `f = [f₀, f₁] ∈ W₂(F[X])` with only odd-degree monomials and `d₀ = deg f₀ > 0`. For the Artin–Schreier–Witt cover `Spec A`, `dim H¹_c(Spec A, E) = d₀ + 2·max(2d₀, d₁) − 3`. | Obus–Pries, JPAA 214, §3.2, Lemma 3.4; Serre, *Local Fields* IV §1 Prop. 4; Riemann–Hurwitz; `dim H¹ = 2g` | C | Arithmetic: upper jumps `d₀` and `u₂ = max(2d₀, d₁)` (Obus–Pries 3.4), lower jumps `d₀` and `2u₂ − d₀`, different `d₀ + 2u₂ + 3`, so `2g = d₀ + 2u₂ − 3` by Riemann–Hurwitz, and `H¹_c` of the one-point complement has dimension `2g`. Splitting it as on the Ree side would leave Obus–Pries, Riemann–Hurwitz and S6, because the different formula is now proved. |
| S6 | `integralBetti : ProperCurveIntegralBetti ℓ` | as R9 | as R9 | C | Shared with Ree. |
| S7 | `normalization : Suzuki.OuterFourier.ProperNormalizationFiniteHOneSurjective ℓ` (`Full/SuzukiEndpoint/OnePointStalk.lean:89`) | Let `P` be proper over algebraically closed `L`, `j : U → P` a quasi-compact open immersion with finite complement, and `ν : Q → P` the normalization of `P` in `U`. Then `ν* : H¹(P, ℤ/ℓ^r) → H¹(Q, ℤ/ℓ^r)` is onto. | `ν_*` exact for integral `ν` (Stacks 04C2); Leray (edge map = `ν*`); a sheaf supported on a closed `i : Z → P` is `i_*i⁻¹` of itself; sheaves on finitely many `L`-points (Stacks 03QP); 099W | C | Standard, not paper-specific. The kernel and cokernel of `Λ → ν_*Λ` are supported on finitely many closed `L`-points, so `H²(ker) = H¹(coker) = 0`. Not audited. |
| S8 | `torsors : FiniteHOneTorsorRepresentation ℓ` | as R4 | as R4 | C | |
| S9 | `gabber : AffineHenselianFiniteHOne ℓ` | as R5 | as R5 | W | |
| S10 | `properFinite : ProperFiniteHOne ℓ` | as R6 | as R6 | W | |
| S11 | `ramification : Suzuki.GrossMonodromy.LaurentKummerRamification` (`SuzukiGrossMonodromyTame.lean:48`) | Let `v(u) = ±1` and `p ∤ m`. (a) Isometric automorphisms of the completed closure surject onto the `μ_m` deck group of `u^{1/m}`. (b) The tame inertia image of order dividing `m` dies on the kernel of (a). | Eisenstein (Serre I §6 Prop. 17); tame extensions of `k((t))` (Serre IV §2 Cor. 4); Abhyankar (Stacks 0BRM) | C | 0BRM gives only the Abhyankar half. |
| S12 | `exceptional : ExceptionalCharacters n T̄` (`SuzukiGrossMonodromy.lean:40`) | **Data.** Two irreducible representations of `Sz(q)` on `T̄^D` whose characters differ at an element of the Borel subgroup. | Suzuki, Ann. of Math. 75 (1962), Thm 13 | W | Existence only. |
| S13 | `rank : Katz.WittAiry.WittAiryRank` (`SuzukiWittAirySource.lean:29`) | Let `k` be algebraically closed of characteristic 2, `deg b = d` odd `≥ 3`, `2 deg a < d`. Then `R¹π_!(L_χ(a, b) ⊗ L_{ψ₂}(tx))` (`χ` faithful on `ℤ/4`) is lisse of rank `d − 1` on `𝔸¹`. | Brylinski / Kato (Swan conductor of Witt characters); Laumon 2.3.1.1; Katz GKM 8.5; Grothendieck–Ogg–Shafarevich. AKNOT §1 for their phases. | C | |
| S14 | `swan : Katz.WittAiry.WittAirySwan` (`SuzukiWittAiryInertia.lean:28`) | Every `I(∞)`-stable subspace `W` of the stalk satisfies `m·swan = (m+1)·dim W` for an integer `swan`. | Laumon 2.4.3(iii)(b), stationary phase 2.3.3.1; Hasse–Arf | C | |
| S15 | `rigidity : Katz.WittAiry.WittAiryPhysicalRigidity` (`SuzukiWittPhysicalRigiditySource.lean:45`) | Physical rigidity of the Fourier transform of a rank-one Witt sheaf against `d`-dimensional representations of finite quotients of `π₁(𝔸¹)` that agree with it on `I(∞)`. | Katz, *Rigid Local Systems*, Thm 3.0.2, then Thm 5.0.2 (numbers confirmed as for R16); Šuch Prop. 7.4–7.5 for `FT(L_ψ(f))` | C | Weaker than published (finite image). The case `2 ∣ d` was checked. |
| S16 | `subgroup : ConnectedRegularCoverSubgroup` | as R12 | as R12 | C | |
| S17 | `invariance : FrobeniusFactorEtaleInvariance` | as R13 | as R13 | W | |
| S18 | `normal : NormalOpenFundamentalSurjectivity` | as R14 | as R14 | W | |
| S19 | `inertia : Suzuki.GrossMonodromy.AffineBoundaryInertiaGeneration` (`SuzukiAffineInertiaFillingSource.lean:44`) | An open normal subgroup of `π₁(𝔾_m, z)` that contains the inertia at the filled point `c = 0`, along every path, contains `ker(π₁(𝔾_m) → π₁(𝔸¹))`. | Stacks Lemma 58.13.2, Tag 0BTD, specialized to `𝔸¹ ⊃ 𝔾_m` | W | Coordinates checked. The topology is profinite: `FiniteEtaleFundamentalGroup` is an `abbrev` for `Aut F`, and the scoped instance comes from `open Ladic`. Checked by reading, not by elaboration. |

**Suzuki count: 19 hypotheses.** P 0. W 7 (S3, S9, S10, S12, S17, S18, S19). C 11 (S2, S4–S8, S11,
S13–S16). K 1 (S1). B 0. There are also two data arguments, `C` and `K`.

**Both families together: 23 distinct hypotheses.** P 0, W 9, C 13, K 1, B 0.
- Eleven are shared: the realization, 0A5G, the universal-homeomorphism invariance, torsors, Gabber,
  finiteness, Betti, proper-support fibre, and the three fundamental-group inputs.
- Four are Ree-only (R8, R11, R15, R16) and eight are Suzuki-only (S5, S7, S11–S15, S19).

---

## 3. Removed or proved in version 2

Every declaration named below is in this repository and is covered by the build, axiom check and
kernel replay recorded in `VERIFY.md`.

### 3.1 Proved in Lean, removed from the endpoints

| Former hypothesis | Family | Proved by |
|---|---|---|
| `Katz.LaurentCompletionTheory` | Ree | `Katz.laurentCompletionTheory` (`Full/Mathlib/LaurentCompletion.lean:500`), using `CompletionAlgClosed.isAlgClosed_of_denseRange` (`Full/Mathlib/CompletionAlgClosed.lean:87`) |
| `Ree.DefiningField.PrymModel.TotallyRamifiedDifferentFormula` | Ree | `Full.Different.ree_totallyRamifiedDifferentFormula` (`Full/Different/TotallyRamifiedDifferentBridge.lean:15`) |
| `Katz.AnalyticSite.EtaleFinitePointOpenClosedExactness` | Ree (version-1 route) | `Katz.AnalyticSite.etaleFinitePointOpenClosedExactness` (`Full/Etale/OpenClosedExactness.lean:384`). The new route does not use it. |
| `Suzuki.ChartInertia.IsometricAutomorphismExtension` | Suzuki | Narrowed form `ChartIso.isometricExtension_complete` (`Full/Mathlib/IsometricExtension.lean:158`); use sites `Suzuki.ChartInertia.borel_surjective_free` and `Suzuki.GrossMonodromy.closureAlgebraicCore_lift_free` (`Full/Mathlib/IsometricExtensionUses.lean:91, 131`); wired through `Full/SuzukiIntegration/` (`katzSuzukiAffineImageFromNormalChartImage_free`, `:128`). The general statement (arbitrary `M`) is not proved and is no longer needed. |
| `Suzuki.GrossMonodromy.CompleteValuationTheory` | Suzuki | Every use site replaced: `completeValuationTheory_closure` (`Full/Mathlib/GrossValuedClosure.lean:41`), `Katz.FullFundamental.completeValuationTheory_laurentHenselian` and `completeValuationTheory_uniqueLaurent` (`Full/Fundamental/CompleteValuation.lean:39, 48`), `closure_henselian_subfield_free` (`Full/Mathlib/GrossHenselian.lean:23`), and the `_free` copies in `Full/SuzukiIntegration/`. The structure as stated (all Henselian fields) is not proved and is no longer needed. |
| `Suzuki.GrossMonodromy.BorelDegreeBound n Ebar` | Suzuki | `Suzuki.GrossMonodromy.borelDegreeBound_of_one_le` (`Full/Groups/BorelDegreeBoundProof.lean:44`), by counting, for `n ≥ 1` |
| `Suzuki.OuterFourier.OuterOnePointCompactificationExists` | Suzuki (intermediate version-2 input) | `Suzuki.OuterFourier.outerOnePointCompactificationExists` (`Full/SuzukiEndpoint/OnePointStalk.lean:142`) via `Suzuki.SuzukiEndpoint.exists_onePointCompactification` |
| `Ree.DefiningField.PrymModel.SmoothProperCurveModelUniqueness` (R7) | Ree | `Full.CurveModel.smoothProperCurveModelUniqueness` (`Full/CurveModel/Final.lean:52`) |
| `Ree.RationalEquationField.SignedProperChartModelExists` (BLOCKED) | Ree | Replaced by one explicit Artin–Schreier model per Gaussian component (§4) and the standard R2. The chart maps are all proved (§4). |
| R2′ `splitGenerator` (an identity about the library's critical scalar-extension isomorphism) | Ree | `Ree.RationalEquationField.reeSplitInputs_proved` (`Full/ComponentModel/ReeSplitGeneratorProof.lean`) |
| R2″ `originAffine : ReeOriginAffineInput` (the origin affine chart piece) | Ree | `Ree.RationalEquationField.reeOriginAffineInput_proved` (`Full/ComponentModel/ReeOriginAffineProved.lean`), from `reeOriginAffineInput_of_values` (`ReeOriginAffinePiece.lean`) and `originConstZ`, `originConstW` (`ReeOriginConstValues.lean`) |
| `Suzuki.GrossMonodromy.SuzukiNormalProperChartModel` (BLOCKED) | Suzuki | Replaced by one explicit two-level Artin–Schreier–Witt model per leaf (§4) and the standard S2. |
| `Suzuki.ComponentModel.Assembly.SuzukiNu0Properties` | Suzuki (intermediate version-2 input) | `suzukiNu0Properties` (`Full/ComponentModel/SuzukiNu0Closed.lean:18`) |
| `Suzuki.ComponentModel.Assembly.SuzukiChartsReduce` | Suzuki (intermediate version-2 input) | `suzukiChartsReduce` (`Full/ComponentModel/SuzukiChartsClosed.lean:18`), from `suzukiChartsReduce_of_own` (`SuzukiChartsFinal.lean:169`) and `suzukiOwnReduce` (`SuzukiOwnReduce.lean:176`) |
| Fields `pullLisse`, `descendLisse`, `twoPullbacks` of `Katz.PointedLisseFunctoriality` | both | `Katz.FullLisse.pullLisse`, `Katz.FullLisse.descendLisse` (`Full/Lisse/LisseLocal.lean:42, 95`), `Katz.FullLisse.CanonicalPointedRealization.twoPullbacks` (`Full/Lisse/Reduction.lean:93`). What remains is R1/S1. |

### 3.2 Derived from another hypothesis, so two families now share one input

| Former hypothesis | Now derived from | Theorem |
|---|---|---|
| `Katz.PointedPowerCoverSubgroup` | R12 | `Katz.FullFundamental.pointedPowerCoverSubgroup_of_connectedRegular` |
| `Katz.AffinePowerFundamentalInvariance` | R13 | `Katz.FullFundamental.affinePowerFundamentalInvariance_of_frobeniusFactor` |
| `Katz.AffineOpenFundamentalSurjectivity` | R14 | `Katz.FullFundamental.affineOpenFundamentalSurjectivity_of_normalOpen` |
| `Ree.DefiningField.PrymModel.IntegralCurveBettiGenus` | R9 = S6 | `Ree.DefiningField.PrymModel.onePoleArtinSchreierCompactHOne_ofProper` (`Full/Mathlib/BettiUnify.lean:97`), wired by `katzOriginalReeGeometricMonodromyOfChartImage'_properBetti` (`Full/ReeIntegration/BettiEndpoint.lean`) |
| The second copy of `ProperHenselianFiniteHOne` | R3 = S3 | `properHenselianFiniteHOne_ree_iff_suzuki` (`Full/Assembly/Theorem1.lean:35`) |

### 3.3 Paper-specific comparisons replaced by smaller inputs

These are replacements, not proofs.

- **Ree.** `SignedFiniteAdicTorsorComparison` covered Huber and Hansen comparison, ordinary
  specialization and Mieda's compact transfer.
  - It is replaced by the per-component models of §4 (proved) together with R2, R3, R4
    and R5. The intermediate endpoint `reeTheorem1` (`Full/Assembly/Theorem1.lean`) takes a
    BLOCKED proper chart model instead; `reeMainTheorem` does not (§3.1).
  - The step uses `Ree.RationalEquationField.signedAlgebraicChartImage_of_componentGeometry`
    (`Full/ComponentModel/GlueReeInstance.lean`), through the generic `Ree.ChartImage.chartImage_of_properModel`
    and its coproduct case `Ree.ChartImage.chartImage_of_coproductModels`.
  - `HenselianFiniteEtaleEquivalence` and `FiniteCyclicAffineTorsorRealization` were used only with
    that comparison, so they left the endpoint with it.
- **Suzuki.** `SmoothNearbyCyclesComparison` (field `nearby`) is replaced by the per-leaf models of
  §4 (proved) together with S2, S3, S7, S8, S9 and S10.

### 3.4 Note

`HenselianFiniteEtaleEquivalence` (Stacks 09ZL) is proved at its use site
  (`signedFiniteEtaleReduction_equivalence_proved`, `Full/Henselian/ChartUseSite.lean:71`). It is
  not a hypothesis of either endpoint.

---

## 4. The per-component route (replaces the BLOCKED proper chart models)

The paper's restriction lemma for `H¹` (the chart image) needs a model over the valuation ring `𝒪`
of the complete algebraically closed field `L` in which each chart of the generic curve reduces to
the corresponding residue curve. The intermediate endpoints of `Full/Assembly/Theorem1.lean` take
such a model as a BLOCKED hypothesis (§3.1). `MainTheorem.lean` replaces it by **one explicit model
per component**, proved in Lean (`Full/ComponentModel/`), and one standard proposition, R2 = S2.

**The models.**
- Ree, per Gaussian component `k` (the origin and each critical sheet): `asModel 𝒪 3 M F_k`
  (`ASModel.lean:372`), the Artin–Schreier model `W³ − W = F_k(Z)` glued over `ℙ¹_𝒪`. It is proper
  over `𝒪`, which is Henselian. Its closed fibre is the residue curve `y³ − y = w²` together with a
  unibranch cusp at infinity (`F̄_k = X²`).
- Suzuki, per leaf `z`: the two-level Artin–Schreier–Witt cover `asCover` (`ASCoverModel.lean:48`)
  over `asModel 𝒪 2 …`, with closed fibre the leaf curve `v² + v = u^{h+1} + u^{2h+1}` plus a
  unibranch cusp.
- In both cases the normalisation `ν : X₀ → 𝒳₀` of the closed fibre is integral, universally
  injective and surjective, hence a universal homeomorphism. R2 = S2 (Stacks 03SI with 04DF, read
  through 099W) makes `ν*` bijective on `H¹(−, ℤ/ℓ^r)`, which supplies the `extend` step.

**The gluing.** `ComponentGeometry` → `componentModel_of_geometry` → `chartImage_of_coproductModels`
(`GlueComponentModel.lean:118, 89, 183`; Suzuki copy in `GlueSuzukiCopy.lean`). The chart image
then follows from the component models with R2, R3 (0A5G) and R5 (Gabber)
(`signedAlgebraicChartImage_of_charts`). The next step, `signedProperOfAlgebraicChartImage`, adds R4
and uses R5, R6, and R8 and R9 for the rank of compact `H¹`. §3.3 lists only R2, R3, R4 and R5
because R6, R8 and R9 were already inputs of version 1 (R9 as `IntegralCurveBettiGenus`, §3.2).

**The chart maps.** Each chart `Spec B_i` must map into each component model, agreeing with the
generic map and reducing to the residue curve on the component's own chart and to the cusp
elsewhere.
- Suzuki: all proved (`suzukiChartsReduce`, `suzukiNu0Properties`).
- Ree, proved: the cusp pieces at the origin on every critical chart (`reeOriginCusp_pieces`,
  `ReeCuspPiecesOrigin.lean:85`); on each critical sheet, the sheet data and its reduction
  (`reeSheetData`, `reeSheetData_reduce`), the cusp pieces on every other chart
  (`reeSheetCusp_pieces`, `ReeCuspPiecesSheet.lean:46`), and the split chart from its coordinate
  data (`reeSheetSplit_piece_of_inputs`, `ReeSheetSplitRee.lean:52`). The assembly
  `reeCharts_of_inputs` is in `ReeChartsClosed.lean`.
- Ree, also proved (the two chart inputs whose kernel cost is discussed below):
  - `ReeSplitInputs` (the coordinate data of the split chart): `reeSplitInputs_proved`
    (`ReeSplitGeneratorProof.lean`), from `reeSplitInputs_of_generator` and
    `gaussianScalarExtension_root`.
  - `ReeOriginAffineInput` (the affine chart of the origin component on its own chart):
    `reeOriginAffineInput_proved` (`ReeOriginAffineProved.lean`). It combines the assembly
    `reeOriginAffineInput_of_values` (`ReeOriginAffinePiece.lean`) with the constant-model values
    `originConstZ`, `originConstW` (`ReeOriginConstValues.lean`).
- **How the kernel cost was handled.** These inputs are identities about the library's
  scalar-extension isomorphisms (`gaussianScalarExtension`, `kummerScalarExtension`). Those are
  defined by a cast `Eq.mp` along a phase equation. If the kernel compares two non-identical
  applications of such a map, it reduces the cast, which means deciding the phase equation by
  polynomial computation (the kernel diagnostics show `AddMonoidAlgebra.coeffEquiv` and
  `unitGaussPolynomial` being unfolded). In tests it did not finish within 1.6M heartbeats, nor in a
  21-minute run without a heartbeat limit. Two techniques avoid it, and neither changes any
  mathematics:
  - do the pointwise computation in lemmas generic in the isomorphism or in the chart model, where
    the kernel cannot unfold it (`genTensorValue`, `genOneValue`, `originChart_exists_of_comp`);
  - at concrete instances, move between statements only along unapplied equalities with
    `kernel_bridge` (`Full/Mathlib/KernelBridge.lean`).

  With them, `ReeSplitGeneratorProof.lean`, `ReeOriginConstValues.lean` and
  `ReeOriginAffineProved.lean` each check in seconds.

---

## 5. Citation corrections in version 2

- The version-1 README and the library docstrings carried several wrong or inexact citations. All
  are corrected in version 2 (comment-only edits to the docstrings):
  - 0BAM → 0BQN/04DZ;
  - SGA 1 IX → 0BQI;
  - 0BME/09EA → Bourbaki AC VI §8.6;
  - 099R → 099W.
- The `CompleteValuationTheory` docstring says "complete discretely valued", but the statement is
  more general. The hypothesis has left the endpoint, so this no longer affects Theorem 1.
- The docstring of `Ree/ReeCurveGluing.lean` said smoothness at infinity was unproved. It now points
  to `gluedStructure_smooth_proper`, which proves it.
- Further citation fixes from the AI audits, applied to the docstrings:
  - `CurvePicardNormTheorem` (`ReePrymWeilNorm.lean:52`) and `CurvePrymRepresentability`
    (`ReePrymWeilPrymVariety.lean:44`) cited Stacks 0BCX, which is a definition; the results are
    Lemma 31.18.2 (0BCY) and Lemma 31.18.6 (0BD2). 0B9R is over separably closed fields only; for a
    finite field with a rational point the citation is Milne, *Jacobian Varieties*, §1.
  - `ConnectedGeometricPointPaths` (`ReeArithmeticBaseChangeSquare.lean:32`) cited "SGA 1 V, Thm 4.1";
    it now cites Stacks 0BNB (Galois category) with 0BN4 and 0BMV (fibre functors are isomorphic).
  - `WardDegreeDCharacterTable` (`ReePolynomialFourierTheorems.lean:128`) now cites, besides Ward,
    Kemper–Lübeck–Magaard, *Matrix generators for the Ree groups ²G₂(q)*, Comm. Algebra 29 (2001),
    407–413, which identifies `ReeMatrixGroup` with ²G₂(q).
- The rigidity docstrings (`ReePolynomialRigiditySource.lean`, `SuzukiWittPhysicalRigiditySource.lean`)
  give *Rigid Local Systems* Thm 3.0.2 and Thm 5.0.2, the numbers confirmed for R16.

---

## 6. The rest of the paper: the Ree coordinate, the Pryms, Theorem 2 for the sheaf

**Endpoints** (`Full/Assembly/ReePrymMain.lean`, `Full/Assembly/ReeTheorem2Sheaf.lean`; each file ends
with `#print axioms`, recorded output (`VERIFY.md`) `[propext, Classical.choice, Quot.sound]` for all
six declarations):

| Paper | Lean | Hypotheses |
|---|---|---|
| §1, "The Ree coordinate": over `𝔽_q` the normalized Fourier stalk is the pullback of Gross's system; arithmetic image `Ree(q)` | `reeDefiningFieldArithmeticMain` | R1–R6, R8–R16 (as `reeMainTheorem`), P1–P3 |
| §1, Prym over `𝔽_{q^m}`: dimension `D`, point count `−2D q^{2mM}`, `Frob^{4M} = q^{2mM}` on the Tate module, isogenous to `E^D` for some supersingular elliptic curve `E` | `reePrymDefiningFieldMain` | R1–R6, R8–R16, P1–P4, P6–P9 |
| §1, Prym Frobenius polynomial `= charpoly(F_t ⊕ (−1)^m F_t)` | `reePrymFourierPolynomialMain` | R1–R6, R8–R16, P1–P6 |
| §1, every geometric Prym fibre has slope 1/2 | `reePrymClosedNewtonLocusMain` | as `reePrymDefiningFieldMain`, **plus N1** |
| Theorem 2 read as a stalk trace: `Tr(Frob_t) = β^{2n+1}(#{y : y² + y^{3h} = 1 − t} − 1)` | `reeTheorem2_stalkTrace` | R15 only |
| Theorem 2, table, rounding, subfields (exponential sums) | `katz_ree_trace`, `definingField_table`, `rounded_definingField_traceFrequency`, `subfield_table` | none |

**How the paper-specific comparison left these endpoints.** The version-1 statements take
`ReeLocalComparisonAt` (field `nearby`). It is now a theorem, `reeLocalComparisonAt_proved`, from
R2–R6, R8–R10 and the chart constructions of §4, by the same route as `reeMainTheorem`
(`signedAlgebraicChartImage_of_charts` → `signedProperOfAlgebraicChartImage` →
`reeLocalComparisonFromProper_properBetti`). The étale path `mark` of the version-1 statements is no
longer an argument: it comes from P2 on the connected `actualGm n` (`reeRoute_nonempty`). Paths that
the conclusions depend on stay universally quantified; `reeRoute_nonempty` and
`reeFourierParameterPath_nonempty` show they exist. `TotallyRamifiedDifferentFormula` and
`SmoothProperCurveModelUniqueness` are supplied by their proofs (§3.1).

**Additional hypotheses** (checked by two independent AI audits; none false, vacuous, or stronger
than published):

| # | Lean name (file:line) | What it says | Citation | Status | Audit notes |
|---|---|---|---|---|---|
| P1 | `WardDegreeDCharacterTable` (`ReePolynomialFourierTheorems.lean:128`) | Every irreducible degree-`q²−q+1` representation of `ReeMatrixGroup m` (`m ≥ 1`) over an algebraically closed characteristic-zero field has all traces in `{1−q, −1, 0, 1, 3, D}`. | Ward, Trans. AMS 121 (1966), table pp. 87–88; Kemper–Lübeck–Magaard (2001) for `ReeMatrixGroup` = ²G₂(q) | C | Ward's table for ²G₂(q), transported to `ReeMatrixGroup` by Kemper–Lübeck–Magaard; only the set of values is stated. The degree-`D` character is unique for every `q ≥ 27` (all other nontrivial degrees exceed it). GAP CTblLib at `q = 27`: values `{−26, −1, 0, 1, 3, 703}` (`supplements/src/ward_ree27_ctbllib.g`). `matrixGroup_card = reeOrder` is proved in Lean. |
| P2 | `ConnectedGeometricPointPaths` (`ReeArithmeticBaseChangeSquare.lean:32`) | On a connected scheme, any two geometric points (possibly with different algebraically closed fields) have isomorphic fibre functors. | Stacks 0BNB with 0BN4, 0BMV; SGA 1 V §5 | C | No qcqs hypothesis needed. |
| P3 | `AffineGeometricFundamentalExactness` (`ReeArithmeticBaseChangeSquare.lean:19`) | For affine `X/k` with `X_{k̄}` connected, `π₁(X_{k̄}) → π₁(X) → π₁(Spec k)` is exact in the middle. | Stacks Lemma 58.14.3, Tag 0BTX | W | Affine, middle exactness only. |
| P4 | `WeilRationalCurveTheorem` (`ReePrymWeilPolynomial.lean:50`) | For the normal model `X` of a finite separable `L/k(t)` with a `k`-point (`k` finite, char 3), the multiset of `2g` Weil numbers with `#X(𝔽_{q^r}) = q^r + 1 − Σα^r` exists and `|j(α)|² = q` for every embedding. | Weil (1948); Stichtenoth, *Algebraic Function Fields and Codes*, §§5.1–5.2 (L-polynomial and Hasse–Weil) | W | The `k`-point forces constant field `k`. |
| P5 | `CurvePicardNormTheorem` (`ReePrymWeilNorm.lean:52`) | For a finite dominant map of such curves there is a Frobenius-compatible norm `N` on `Pic` with `N ∘ f* = d`. | Stacks Lemma 31.18.2 (0BCY), 31.18.6 (0BD2) | C | Used only in `reePrymFourierPolynomialMain`. |
| P6 | `PicardTateWeilComparison` (`ReePrymWeilTateComparison.lean:22`) | `V_ℓ(Pic X̄) ⊗ Q̄_ℓ` is finite-dimensional, Frobenius is semisimple on it, and its characteristic roots are the Weil numbers of P4. | Weil; Tate, Invent. Math. 2 (1966), Thm 2(a) and Lemma 1; `J(k̄) = Pic⁰(X̄)` | C | |
| P7 | `CurvePrymRepresentability` (`ReePrymWeilPrymVariety.lean:44`) | The Prym (reduced neutral component of the norm kernel) exists as an abelian variety over `k` with `Prym(k̄) → ker N` injective, finite cokernel, Frobenius-compatible. | Milne, *Jacobian Varieties*, §§1, 6; Mumford, *Prym varieties I*, §3; neutral component (SGA 3 VI_A) | C | Derivation: the Jacobians exist over `k` (Milne §1) and carry the norm `N` (0BCY, 0BD2, as P5); the reduced neutral component of `ker N` is a smooth connected closed subgroup (SGA 3 VI_A), hence an abelian variety, of finite index in `ker N`, and Frobenius-compatible because `N` is defined over `k`. Holds in every degree. The conclusions quantify over every such presentation, so they hold for the genuine Prym. |
| P8 | `AbelianVarietyTateRank` (`ReePrymWeilAbelian.lean:73`) | `dim V_ℓ(A) = 2g` for an abelian variety over a finite field, `ℓ ≠ 3`. | Mumford, *Abelian Varieties*, §6 (`A[n] ≅ (ℤ/n)^{2g}` for `n` prime to `p`) | W | |
| P9 | `TateScalarIsogenyTheorem` (`ReePrymWeilAbelian.lean:83`) | If `Frob^d` is a scalar on `V_ℓ(A)`, then over `𝔽_{q^d}` `A` is isogenous to `E^g` with `E` a supersingular elliptic curve. | Tate, Invent. Math. 2 (1966), Thm 2(d), (d2) ⇒ (d5) | C | The Lean `E` is existential and supersingular; the paper's `E : y² = x³ − x` then follows by Tate's Thm 1 (both have Frobenius `q^{2mM}` over `𝔽_{q^{4mM}}`), which is not formalised. |

**N1, the one input that is still the paper's own** (`reePrymClosedNewtonLocusMain`, arguments
`Z`, `closed`, `fiber`). Lean proves: every closed `Z` in the parameter line that contains each
algebraic parameter at which the finite-field Prym statement holds contains every point, including
the generic point (`closedLocus_of_algebraicClosurePoints`); and that statement holds at every
algebraic parameter (`katzReePrym_geometricParameter`). The paper's conclusion is the instance
`Z` = the supersingular Newton locus of the relative Prym. That this `Z` is closed is
Grothendieck–Katz (Katz 1979, Thm 2.3.1; Oort, §1.4), which is standard. That its closed points are
the finite-field Pryms of the library needs the relative Prym of the paper's compactified family:
the weighted-homogeneous model is smooth and proper with geometrically connected fibres, and `1 − ι`
cuts out the Prym summand of the relative Jacobian's 3-divisible group (Milne §8, Mumford §3). That
family computation is the paper's own; Mathlib has no relative Picard schemes, abelian schemes over a
base or Newton polygons in which to state it. **Status B.** For the generic fibre, the slope-1/2
statement is therefore conditional on N1. At every closed point (every algebraic parameter) it is
proved from standard results, through `reePrymDefiningFieldMain` (supersingular power after a finite
extension).

**The sign convention of R15, machine-checked.** R15 (the trace formula) is true only with the
additive character `ψ = definingAdditiveValue ℓ = χ₃(−·)` it states; with the opposite convention it
would be false and every Ree endpoint would hold vacuously. `Full/Assembly/ReeASFrobeniusSign.lean`
proves, for the library's own `primeASLadicSheaf 3 ℓ c` over a finite field `k` of characteristic 3
and the library's own stalk operator `Suzuki.pointSectionsAction … (krullFieldSpecIso σ).inv` (the
operator of `polynomialStalkTrace`), with `σ z = z^{#k}`:
- `primeAS_pointSections_finrank`: the stalk has dimension one;
- `stalkFrobenius_eigenvector`: it has a nonzero eigenvector with eigenvalue `ψ(Tr c)`;
- `stalkFrobenius_trace_eq`: the trace is `ψ(Tr c)`.

So the local terms of the Grothendieck–Lefschetz formula for the library's sheaves are exactly those
of R15 (the quadratic Kummer factor is `±1` and convention-free). Axioms
`[propext, Classical.choice, Quot.sound]`; `leanchecker` replay passed. R15 itself (the trace
formula for `R¹π_!`) remains a cited standard result.

**Not in Lean, and not needed for any theorem.**
- The remark on `𝔽_{27²}` (§2: trace 1 against fibre value 7 at `t = 1`; frequencies 280, 225, 196,
  28; 499 pointwise failures) is recomputed independently for both characters, and agrees
  (`supplements/src/check_ree_f729_remark.py`).
- The fourth moments of Supplements A and B (`q = 32, 128`) are an independent check of two Suzuki
  cases, not part of any proof; their certificates are in `supplements/`.
- The written arguments that the Lean proof replaces by its own route (the rigidity lemma on the
  punctured line, the simultaneous restriction lemma, Supplements C–E, the Frobenius orders at the
  mark) are not formalised as written; the results they support are.

