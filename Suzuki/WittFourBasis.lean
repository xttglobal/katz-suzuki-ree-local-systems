/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittAlgebra

/-! Reindex the proved power basis by the four pairs of exponents.
-/

namespace Suzuki

variable {A : Type*} [CommRing A] [Nontrivial A]

noncomputable def wittFourBasis (f : W₂ A) : Module.Basis (Fin 2 × Fin 2) A (WittAlgebra f) :=
  (wittBasis f).reindex ((finCongr (asPowerBasis_dim (f.coeff 0))).prodCongr
    (finCongr (asPowerBasis_dim (wittSecondParameter f))))

theorem wittFourBasis_apply (f : W₂ A) (ij : Fin 2 × Fin 2) :
    wittFourBasis f ij = wittGeneratorZero f ^ ij.1.val * wittGeneratorOne f ^ ij.2.val := by
  rw [wittFourBasis, Module.Basis.reindex_apply, wittBasis_apply]
  rfl

end Suzuki
