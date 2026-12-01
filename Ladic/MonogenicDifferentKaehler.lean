/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.MonogenicKaehler
public import Ladic.MonogenicDifferent

/-! Comparison of the trace-dual different and the annihilator of the
relative Kähler module for a monogenic Dedekind extension. -/

@[expose] public noncomputable section
namespace Ladic

variable {A K B L : Type*} [CommRing A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra A B] [Algebra B L] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L] [IsFractionRing B L]
  [FiniteDimensional K L] [IsDomain A] [IsFractionRing A K]
  [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
  [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B]

include K L in
theorem differentIdeal_eq_annihilator_kaehler_of_adjoin (x : B)
    (hx : Algebra.adjoin A ({x} : Set B) = ⊤) :
    differentIdeal A B = Module.annihilator B Ω[B⁄A] := by
  rw [differentIdeal_of_adjoin (K := K) (L := L) x hx,
    integralMonogenicKaehler_annihilator x (IsIntegralClosure.isIntegral A L x) hx]

end Ladic
