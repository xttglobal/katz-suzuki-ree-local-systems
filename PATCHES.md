# Source patches

The `Ladic`, `Ree` and `Suzuki` modules of this library were written for the two families
separately and are compiled together here. Five source files are adapted to make them
consistent. No statement, definition or hypothesis is changed; no `sorry`, axiom or option is
added.

## `Ladic/NativeSheafHOnePairingClass.lean`

```diff
-  let b' := b.precomp (nativeSheafHOneTorsorClassHom F P).inv
+  let b' := b.precomp F (nativeSheafHOneTorsorClassHom F P).inv
```

`Ladic.ModuleTensorFramePairing` and `Ladic.SheafH1TorsorClass` were written against two
versions of `Ladic.AbelianSheafTorsor.Pairing.precomp`, the first with the coefficient sheaf
implicit, the second with it explicit. Modules that import both cannot be compiled, so
`ModuleTensorFramePairing` uses the declaration of `SheafH1TorsorClass` and passes the
coefficient sheaf explicitly at its call site. This file was written against the implicit
version and receives the same one-argument adaptation.

## `Ladic/NativeBinaryOpenGeometricLineGluing.lean`

```diff
 set_option backward.defeqAttrib.useBackward true
+attribute [local instance] nativeLineOverWeakSheafify
 universe u
```

With the adapted `ModuleTensorFramePairing` this file imports nineteen more modules, and
instance search for
`(sheafToPresheaf ((Opens.grothendieckTopology V).over _) AddCommGrpCat).IsRightAdjoint`
then exceeds its default limit. The patch enables the existing instance
`Ladic.nativeLineOverWeakSheafify` (declared in `Ladic/NativeRankOneTrivializations.lean`), as
forty other files of the library already do. `IsRightAdjoint` is a proposition, so the choice
of instance does not affect any term.

## `Suzuki/QuadraticValuationCoordinates.lean`

```diff
 import Mathlib.RingTheory.Valuation.Integral
+import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
```

This file was written against a version of `Suzuki.Parameters` that imported `Mathlib.Tactic`,
which brought in `GCDMonoid.toIsIntegrallyClosed`, the instance that makes a valuation ring
integrally closed. The module-system version of `Suzuki.Parameters` used here (required by the
module-system files that import it) imports four Mathlib files only, so this file imports the
one Mathlib file that provides the instance.

## `Ladic/NormedCharacteristicTwoWittGauge.lean` and `Ladic/NativeFrobeniusTraceScalar.lean`

```diff
-local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
+local instance instFactPrimeTwoWittGauge : Fact (Nat.Prime 2) := ⟨by decide⟩
```

```diff
-local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
+local instance instFactPrimeThreeFrobeniusTrace : Fact (Nat.Prime 3) := ⟨by decide⟩
```

The characteristic-two and characteristic-three modules each declared an anonymous local
instance, and Lean gave both the same automatic name, `Ladic.instFactPrimeOfNatNat_ladic`, so no
single environment could import both families. With explicit names the root module
`KatzSuzukiRee` imports all main modules, and `Axioms.lean` checks the axioms of all main results
in one environment.
