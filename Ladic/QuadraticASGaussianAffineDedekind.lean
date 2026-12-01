/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASCurveElliptic
import Ladic.QuadraticASProperSpecialFiberOpen
import Ladic.PrimeASEtale
import Mathlib.RingTheory.Unramified.Dedekind

/- The Gaussian affine coordinate rings are Dedekind domains. The
Artin--Schreier presentation is finite unramified over K[z]; its domain
property comes from the elliptic coordinate ring. No regularity,
normalization or class-group hypothesis is imposed. -/
noncomputable section
namespace Ladic
open Polynomial
set_option autoImplicit false

private theorem dedekind_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [IsDedekindDomain A] (e : A ≃+* B) : IsDedekindDomain B := by
  letI : IsDomain B := e.symm.toMulEquiv.isDomain A
  letI : IsNoetherianRing B := isNoetherianRing_of_ringEquiv A e
  letI : Ring.DimensionLEOne B := Ring.DimensionLEOne.of_ringEquiv e.symm
  letI : IsIntegrallyClosed B := IsIntegrallyClosed.of_equiv e
  exact {}

variable (K : Type) [Field K] [CharP K 3]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

instance quadraticASCurve_isDomain : IsDomain (QuadraticASCurveAlgebra K) :=
  (quadraticASCurveEllipticEquiv K).toRingEquiv.toMulEquiv.isDomain
    (QuadraticASEllipticAlgebra K)

instance quadraticASCurve_isDedekindDomain : IsDedekindDomain (QuadraticASCurveAlgebra K) :=
  isDedekindDomain.of_formallyUnramified K[X] (QuadraticASCurveAlgebra K)

instance quadraticASElliptic_isDedekindDomain : IsDedekindDomain (QuadraticASEllipticAlgebra K) :=
  dedekind_of_ringEquiv (quadraticASCurveEllipticEquiv K).toRingEquiv

namespace GaussianProper

def affineEllipticEquiv : AffineAlgebra K ≃ₐ[K] QuadraticASEllipticAlgebra K :=
  (asAffineEquiv (K := K)).symm.trans (quadraticASCurveEllipticEquiv K)

instance affine_isDedekindDomain : IsDedekindDomain (AffineAlgebra K) :=
  dedekind_of_ringEquiv (affineEllipticEquiv K).symm.toRingEquiv

end GaussianProper
end Ladic
