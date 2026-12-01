/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.IntegralWitt

/-! Residue-preserving AS and AS-Witt lifting in a Henselian local ring.
These use the Witt Frobenius and the natural coefficient map.
-/

namespace Suzuki

open Polynomial IsLocalRing

variable {R : Type*} [CommRing R] [CharP R 2]

instance residueField_charTwo [IsLocalRing R] : CharP (ResidueField R) 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by
    rw [← map_ofNat (residue R) 2, CharTwo.two_eq_zero, map_zero])

variable [HenselianLocalRing R]

theorem henselian_as_lift (f : R) (r : ResidueField R)
    (hr : r ^ 2 + r = residue R f) :
    ∃ a : R, a ^ 2 + a = f ∧ residue R a = r := by
  obtain ⟨a₀, ha₀⟩ := residue_surjective r
  have hf : (scalarASPolynomial f).eval a₀ ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, scalarASPolynomial_eval, map_add, map_add, map_pow, ha₀,
      hr, CharTwo.add_self_eq_zero]
  obtain ⟨a, ha, har⟩ := HenselianLocalRing.is_henselian (scalarASPolynomial f)
    (scalarASPolynomial_monic f) a₀ hf (by simp [scalarASPolynomial_derivative])
  refine ⟨a, CharTwo.add_eq_zero.mp (by simpa [IsRoot, scalarASPolynomial_eval] using ha), ?_⟩
  rw [← residue_eq_zero_iff, map_sub, ha₀, sub_eq_zero] at har
  exact har

theorem henselian_witt_as_lift (f : W₂ R) (r : W₂ (ResidueField R))
    (hr : W₂.artinSchreier r = W₂.map (residue R) f) :
    ∃ a : W₂ R, W₂.artinSchreier a = f ∧ W₂.map (residue R) a = r := by
  have hr₀ := congrArg (fun x : W₂ (ResidueField R) => x.coeff 0) hr
  have hr₁ := congrArg (fun x : W₂ (ResidueField R) => x.coeff 1) hr
  rw [W₂.eq_pair r, W₂.artinSchreier_pair] at hr₀ hr₁
  obtain ⟨a, ha, har⟩ := henselian_as_lift (f.coeff 0) (r.coeff 0) hr₀
  have hb₀ : r.coeff 1 ^ 2 + r.coeff 1 = residue R (f.coeff 1 + a ^ 2 + a ^ 3) := by
    simp only [map_add, map_pow, har]
    change r.coeff 1 ^ 2 + r.coeff 1 + r.coeff 0 ^ 2 + r.coeff 0 ^ 3 = residue R (f.coeff 1) at hr₁
    rw [← hr₁]
    simp [add_left_comm, add_comm, CharTwo.add_cancel_left]
  obtain ⟨b, hb, hbr⟩ := henselian_as_lift (f.coeff 1 + a ^ 2 + a ^ 3) (r.coeff 1) hb₀
  refine ⟨W₂.pair a b, ?_, ?_⟩
  · rw [W₂.artinSchreier_pair]
    apply W₂.ext
    · exact ha
    · simp only [W₂.pair_one_coeff, hb]
      simp [add_left_comm, add_comm, CharTwo.add_cancel_left]
  · rw [W₂.map_pair, har, hbr, ← W₂.eq_pair r]

theorem henselian_witt_as_lift_zero (f : W₂ R) (hf : W₂.map (residue R) f = 0) :
    ∃ a : W₂ R, W₂.artinSchreier a = f ∧ W₂.map (residue R) a = 0 :=
  henselian_witt_as_lift f 0 (by simpa using hf.symm)

end Suzuki
