/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatParameters

@[expose] public noncomputable section

/-! # The cleared matrix identity used for Bruhat factorization -/

namespace Ree

open Matrix

noncomputable def bruhatDiagonal (n : ℕ) (N : ReeField n) : Fin 7 → ReeField n :=
  ![-N⁻¹, N/reeTitsTheta n N, -reeTitsTheta n N/N^2, 1,
    -N^2/reeTitsTheta n N, reeTitsTheta n N/N, -N]

noncomputable def klmSigmaInverse (n : ℕ) (a b c : ReeField n) :
    Matrix (Fin 7) (Fin 7) (ReeField n) :=
  klmSigmaMatrix n (-a) (-b-a*reeTitsTheta n a) (-c+a^2*reeTitsTheta n a-a*b)

noncomputable def bruhatEntry (n : ℕ) (a b c N : ReeField n) (i j : Fin 7) : Prop :=
  let L := bruhatLeft n a b c
  let R := bruhatRight n a b c
  (∑ k : Fin 7, klmSigmaMatrix n a b c i.rev k.rev *
    klmSigmaInverse n R.1 R.2.1 R.2.2 k j) =
  -klmSigmaMatrix n L.1 L.2.1 L.2.2 i j.rev * bruhatDiagonal n N j.rev

theorem reeField_ofNat_eq_zero (n m : ℕ) [m.AtLeastTwo] (hm : 3 ∣ m) :
    no_index (ofNat(m) : ReeField n) = 0 := by
  exact_mod_cast (CharP.cast_eq_zero_iff (ReeField n) 3 m).mpr hm

end Ree
