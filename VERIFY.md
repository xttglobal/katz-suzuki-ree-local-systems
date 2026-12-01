# Verification record

Checked on 1 December 2026 with Lean 4.32.0 and mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`.

## Sources

SHA-256 of the sorted list of SHA-256 sums of every `.lean` file, the lakefile, `lake-manifest.json` and `lean-toolchain`: `1ba666b58fba5a531c73bf71a5d8feaae533b198ea3cf22b69b66a0e0b425f7f`. To reproduce, run this at the repository root:

```sh
find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name 'lakefile.*' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

## Build

`lake build` succeeded (8155 jobs, including the dependencies).

## Axioms

`lake env lean Axioms.lean` reports that all 9 declarations listed there depend only on `propext`, `Classical.choice` and `Quot.sound`:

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
```

## Kernel replay

`lake env leanchecker -v` replayed all 3,469 project modules in the Lean kernel, with no failures.

## Source scan

Outside comments, the project sources contain no `admit`, `axiom` declaration, `native_decide`, `implemented_by` or `@[extern]`, and one `sorry`, in the upstream file `«Adic spaces»/ContinuousValuations.lean` (see below).

## Notes

Part of the build was taken from Lake's cache of an earlier build of the same sources. `lake build --no-build` then reported all 8155 targets up to date, and the kernel replay checked every project module again, one module per process; the README's command checks the same modules in batches of 100.

`PATCHES.md` describes the five adapted source files. The directories `FormalSchemes/` and `«Adic spaces»/` are unmodified third-party libraries under their own licences; `«Adic spaces»/ContinuousValuations.lean` contains an upstream `sorry`, and none of the declarations above depends on it, as the axiom output shows.
