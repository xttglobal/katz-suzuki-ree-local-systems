/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittAlgebraField
import Suzuki.WittAlgebraBaseChange
import Mathlib.RingTheory.Flat.Basic

/-! Injective changes of coefficients induce injective maps on the Witt
algebra, using its proved freeness. A domain generic fiber therefore
implies that the original covering algebra is a domain.
-/

namespace Suzuki

variable {A B : Type*} [CommRing A] [Nontrivial A] [CharP A 2]
  [CommRing B] [Nontrivial B] [CharP B 2] [Algebra A B]

theorem wittBaseChangeHom_injective (f : W₂ A)
    (hAB : Function.Injective (algebraMap A B)) :
    Function.Injective (wittBaseChangeHom (B := B) f) := by
  rw [← wittTensorForward_includeRight]
  exact (wittBaseChangeEquiv (B := B) f).injective.comp
    (Algebra.TensorProduct.includeRight_injective hAB)

theorem wittAlgebra_isDomain_of_baseChange (f : W₂ A)
    (hAB : Function.Injective (algebraMap A B))
    [IsDomain (WittAlgebra (W₂.map (algebraMap A B) f))] : IsDomain (WittAlgebra f) :=
  (wittBaseChangeHom_injective f hAB).isDomain (wittBaseChangeHom (B := B) f).toRingHom

end Suzuki
