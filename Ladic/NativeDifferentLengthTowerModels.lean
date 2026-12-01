/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeDifferentLengthTower
public import Ladic.DedekindDifferentSupport

/-! Different length transitivity from the fraction-field models. -/
@[expose] public noncomputable section
namespace Ladic
attribute [local instance 10] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
variable {A B C : Type*} {K L : Type*} [CommRing A] [CommRing B] [CommRing C]
  [IsDedekindDomain A] [IsDedekindDomain B] [IsDedekindDomain C]
  [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
  [Module.Finite A B] [Module.Finite A C] [Module.Finite B C]
  [Module.IsTorsionFree A B] [Module.IsTorsionFree A C] [Module.IsTorsionFree B C]
  [Field K] [Field L] [Algebra A K] [Algebra C L] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A C L]
  [IsFractionRing A K] [IsFractionRing C L] [Algebra.IsSeparable K L]

include K L in
theorem localizedDifferentLength_tower_of_models (Q : Ideal C) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    localizedDifferentLength A C Q = localizedDifferentLength B C Q +
      (Q.ramificationIdx B : ℕ∞) * localizedDifferentLength A B (Q.under B) := by
  letI : Algebra.IsSeparable (FractionRing A) (FractionRing C) :=
    fractionRing_separable_of_models K L
  exact localizedDifferentLength_tower Q hQ

end Ladic
