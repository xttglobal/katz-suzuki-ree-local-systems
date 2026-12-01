/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.LaurentWildTameAutomorphisms

noncomputable section
namespace Ree.LaurentTower
open CoordinateChange
set_option autoImplicit false

theorem wildAutomorphism_pole (n : ℕ) (a b c : FiniteConstants n) :
    wildAutomorphism n a b c (pole n) = pole n := by
  have hm := map_solution n (pole n) (coordinates n)
    (wildAutomorphism n a b c).toRingEquiv.toRingHom (equations n)
  have hw := wild_solution n (pole n) (constantEmbedding n a) (constantEmbedding n b)
    (constantEmbedding n c) (coordinates n) (constant_pow_q n a) (constant_pow_q n b)
    (constant_pow_q n c) (equations n)
  rw [wildAutomorphism_coordinates] at hm
  exact hm.1.symm.trans hw.1

theorem tameAutomorphism_pole (n : ℕ) (eta : (FiniteConstants n)ˣ) :
    tameAutomorphism n eta (pole n) = constantEmbedding n eta.val * pole n := by
  have hm := map_solution n (pole n) (coordinates n)
    (tameAutomorphism n eta).toRingEquiv.toRingHom (equations n)
  rw [tameAutomorphism_coordinates] at hm
  have hp := hm.1
  change lang n (constantEmbedding n eta.val * (coordinates n).R) = _ at hp
  rw [lang_scalar n (constant_pow_q n eta.val), (equations n).1] at hp
  exact hp.symm

end Ree.LaurentTower
