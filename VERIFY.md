# Verification record

Version 2. Checked on 5 December 2026 with Lean 4.32.0 and mathlib
`81a5d257c8e410db227a6665ed08f64fea08e997`, on a clean clone (no build products copied in;
Mathlib's own build from its cache).

## Sources

SHA-256 of the sorted list of SHA-256 sums of every `.lean` file, the lakefile, `lake-manifest.json` and `lean-toolchain`: `255c4c4d5965511451ecebcb4c26f0d7f7caf39ae7fcd8f7fc7e2ca1cabd337b`. To reproduce, run this at the repository root:

```sh
find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name 'lakefile.*' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The build, axiom check and kernel replay below were run on an earlier state of this release, with
digest `dccc5ddaf671813028be979981ef15d9b8a7ae93a413b68a68118e277a137aae`. The two differ only in
comments and docstrings of 124 Lean files; with comments removed, every file is identical. Each of
those 124 files was elaborated again, without errors, against the build of the earlier state, and
`Axioms.lean` gave the output below.

## Build

`lake build` succeeded (12,322 jobs, including the dependencies). It compiled the 3,666 project
modules of the default targets `KatzSuzukiRee` (version 1) and `Full` (version 2) in about 70 minutes
on eight cores.

## Axioms

`lake env lean Axioms.lean` reports that all 18 declarations listed there depend only on `propext`, `Classical.choice` and `Quot.sound`:

```
'Suzuki.GrossMonodromy.katzSuzukiAffineImageFromProperSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Ree.RationalEquationField.katzOriginalReeGeometricMonodromyOfAdicTorsorsAndEtaleExcision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Ree.RationalEquationField.katzReePrym_fourierPolynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ree.RationalEquationField.katzReePrym_definingField' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ree.RationalEquationField.katzReePrym_closedNewtonLocus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ree.DefiningField.katz_ree_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ree.DefiningField.definingField_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ree.DefiningField.rounded_definingField_traceFrequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ree.DefiningField.subfield_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ree.RationalEquationField.reeMainTheorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Suzuki.GrossMonodromy.suzukiMainTheorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ree.RationalEquationField.reeLocalComparisonAt_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ree.RationalEquationField.reeDefiningFieldArithmeticMain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ree.RationalEquationField.reePrymDefiningFieldMain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ree.RationalEquationField.reePrymFourierPolynomialMain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ree.RationalEquationField.reePrymClosedNewtonLocusMain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ree.RationalEquationField.reeTheorem2_stalkTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReeASFrobeniusSign.stalkFrobenius_trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The first nine are the version-1 declarations; the last nine are new in version 2.

## Kernel replay

`lake env leanchecker -v` replayed all 3,666 project modules in the Lean kernel, in batches of 100,
with no failures (about two hours, one thread). The module list was taken from the build products;
it is identical to the list the README's command produces from the sources.

## Source scan

Outside comments, the project sources contain no `admit`, `axiom` declaration, `native_decide`, `implemented_by` or `@[extern]`, and one `sorry`, in the upstream file `«Adic spaces»/ContinuousValuations.lean` (see below).

## Notes

Version 1 was verified on 1 December 2026: 3,469 modules, the nine version-1 declarations above,
standard axioms only (tag `v1.0.0`). Outside the new library `Full/`, version 2 changes 13
version-1 Lean files only in comments (docstring corrections), changes `Axioms.lean`,
`lakefile.toml`, `README.md`, `VERIFY.md`, `CITATION.cff` and `supplements/README.md`, and adds
`HYPOTHESES.md` and two scripts in `supplements/src/`.

`PATCHES.md` describes the five adapted source files. The directories `FormalSchemes/` and `«Adic spaces»/` are unmodified third-party libraries under their own licences; `«Adic spaces»/ContinuousValuations.lean` contains an upstream `sorry`, and none of the declarations above depends on it, as the axiom output shows.
