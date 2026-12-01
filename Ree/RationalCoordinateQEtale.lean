/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCoordinateNormalizationDifferent
public import Ladic.ClosedPrimeEtale

/-! The Q normalization layer is globally étale, by its checked
closed-prime unramifiedness, finite flatness and finite presentation. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance coordinateEtale_algebra (n : ℕ) :
    Algebra (coordinateRPolynomialRing n) (infinityNormalization n) :=
  coordinateRNormalization_algebra n
local instance coordinateEtale_smul (n : ℕ) :
    SMul (coordinateRPolynomialRing n) (infinityNormalization n) :=
  coordinateRNormalization_smul n
local instance coordinateEtale_module (n : ℕ) :
    Module (coordinateRPolynomialRing n) (infinityNormalization n) :=
  coordinateRNormalization_module n

private theorem closed_primes_unramified (n : ℕ)
    (P : Ideal (infinityNormalization n)) [P.IsMaximal] :
    Algebra.IsUnramifiedAt (coordinateRPolynomialRing n) P := by
  let p := P.under (coordinateRPolynomialRing n)
  letI : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  exact coordinateQNormalization_unramified_at n p P

instance coordinateQNormalization_formallyUnramified (n : ℕ) :
    Algebra.FormallyUnramified (coordinateRPolynomialRing n) (infinityNormalization n) :=
  Ladic.formallyUnramified_of_closedPrimes (coordinateRPolynomialRing n) (infinityNormalization n)
    (closed_primes_unramified n)

instance coordinateQNormalization_etale (n : ℕ) :
    Algebra.Etale (coordinateRPolynomialRing n) (infinityNormalization n) := by
  letI : Algebra.FinitePresentation (coordinateRPolynomialRing n) (infinityNormalization n) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat

end Ree.RationalEquationField
