/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.PhaseDerivative

@[expose] public section

/-! The Fourier phase polynomial, independent of the covering-scheme rank calculation. -/
namespace Ree
open Polynomial
universe u
variable {K : Type u} [CommRing K] [Nontrivial K] [CharP K 3]

noncomputable def fourierPhase (n : ℕ) : K[X][X] :=
  katzPoly n + C (X : K[X]) * X

omit [Nontrivial K] [CharP K 3] in
theorem fourierPhase_specialize (n : ℕ) (t : K) :
    (fourierPhase (K := K) n).map (Polynomial.evalRingHom t) =
      katzPoly n + C t * X := by
  simp [fourierPhase, katzPoly, phasePoly]

end Ree
