/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
import Ladic.KummerSheafExact

/-! The Gm and kernel objects, shared before the transition and
inverse-image construction trees diverge. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme

def kummerGm (X : Scheme.{u}) : Sheaf (ProEt.topology X) Ab.{u+1} :=
  largeProetaleMultiplicativeGroup X

def kummerRoots (X : Scheme.{u}) (n : ℕ) : Sheaf (ProEt.topology X) Ab.{u+1} :=
  largeProetaleRootsOfUnity X n

def kummerPower (X : Scheme.{u}) (n : ℕ) : kummerGm X ⟶ kummerGm X :=
  largeProetaleMultiplicativePower X n

def kummerInclusion (X : Scheme.{u}) (n : ℕ) : kummerRoots X n ⟶ kummerGm X :=
  kernel.ι (largeProetaleMultiplicativePower X n)

private theorem kummerInclusion_mono_proof (X : Scheme.{u}) (n : ℕ) :
    Mono (kummerInclusion X n) := inferInstanceAs (Mono (kernel.ι (largeProetaleMultiplicativePower X n)))

instance kummerInclusion_mono (X : Scheme.{u}) (n : ℕ) : Mono (kummerInclusion X n) :=
  kummerInclusion_mono_proof X n

end Ladic
