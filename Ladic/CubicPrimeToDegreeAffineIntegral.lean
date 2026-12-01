/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CubicPrimeToDegreeIrreducible
import Ladic.PrimeASCoverCore
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.AlgebraicGeometry.Properties

noncomputable section
namespace Ladic
open Polynomial AlgebraicGeometry
variable {K : Type} [Field K]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem cubicPrimeToDegree_affine_irreducible (f : K[X])
    (hpos : 0 < f.natDegree) (hprime : ¬ 3 ∣ f.natDegree) :
    Irreducible (primeASPolynomial 3 f) := by
  apply ((primeASPolynomial_monic 3 f).irreducible_iff_irreducible_map_fraction_map
    (K := RatFunc K)).mpr
  simpa only [primeASPolynomial, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C] using cubicPrimeToDegree_generic_irreducible f hpos hprime

theorem cubicPrimeToDegree_affine_isDomain (f : K[X])
    (hpos : 0 < f.natDegree) (hprime : ¬ 3 ∣ f.natDegree) :
    IsDomain (PrimeASAlgebra 3 f) :=
  AdjoinRoot.isDomain_of_prime
    (irreducible_iff_prime.mp (cubicPrimeToDegree_affine_irreducible f hpos hprime))

theorem cubicPrimeToDegree_affine_isIntegral [CharP K 3] (f : K[X])
    (hpos : 0 < f.natDegree) (hprime : ¬ 3 ∣ f.natDegree) :
    IsIntegral (primeASCover 3 f) := by
  letI := cubicPrimeToDegree_affine_isDomain f hpos hprime
  change IsIntegral (Spec (.of (PrimeASAlgebra 3 f)))
  infer_instance

end Ladic
