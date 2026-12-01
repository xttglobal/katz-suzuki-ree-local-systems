/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.MonogenicDifferentKaehler

/-! The differential module of a monogenic integral closure is the
quotient by its trace-dual different. -/
@[expose] public noncomputable section
namespace Ladic
variable {A K B L : Type*} [CommRing A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra A B] [Algebra B L] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L] [IsFractionRing B L]
  [FiniteDimensional K L] [IsDomain A] [IsFractionRing A K]
  [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
  [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B]

include K L in
def monogenicNativeKaehlerEquiv (x : B)
    (hx : Algebra.adjoin A ({x} : Set B) = ⊤) :
    Ω[B⁄A] ≃ₗ[B] B ⧸ differentIdeal A B := by
  rw [differentIdeal_of_adjoin (K := K) (L := L) x hx]
  exact integralMonogenicKaehlerEquiv x (IsIntegralClosure.isIntegral A L x) hx

end Ladic
