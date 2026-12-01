/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.MonogenicLocalizedDifferent

/-! A unit localized different has quotient length zero. -/
@[expose] public noncomputable section
namespace Ladic
set_option backward.isDefEq.respectTransparency false

theorem localizedDifferentLength_eq_zero_of_mapped_top
    (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [IsDomain A] [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B]
    (Q : Ideal B) [Q.IsPrime]
    (h : letI : Algebra B (Localization.AtPrime Q) := OreLocalization.instAlgebra
      (differentIdeal A B).map (algebraMap B (Localization.AtPrime Q)) = ⊤) :
    localizedDifferentLength A B Q = 0 := by
  letI : Algebra B (Localization.AtPrime Q) := OreLocalization.instAlgebra
  unfold localizedDifferentLength
  rw [h]
  exact Module.length_eq_zero

end Ladic
