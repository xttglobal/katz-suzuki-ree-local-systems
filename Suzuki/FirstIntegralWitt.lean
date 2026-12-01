/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstHensel
import Suzuki.HenselianWitt

/-! Integral AS-Witt classes vanish in the constructed first extension
when its coefficient field is algebraically closed. The witness stays in
the valuation ring.
-/

namespace Suzuki

open IsLocalRing

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ)

instance firstValuationRing_charP : CharP (firstValuationRing k n) 2 :=
  (algebraMap (firstValuationRing k n) (FirstExtension k n)).charP Subtype.val_injective 2

theorem first_witt_as_lift_zero (f : W₂ (firstValuationRing k n))
    (hf : W₂.map (residue (firstValuationRing k n)) f = 0) :
    ∃ a : W₂ (firstValuationRing k n), W₂.artinSchreier a = f ∧
      W₂.map (residue (firstValuationRing k n)) a = 0 :=
  henselian_witt_as_lift_zero f hf

variable [IsAlgClosed k]

theorem first_integral_as_surjective (f : firstValuationRing k n) :
    ∃ a : firstValuationRing k n, a ^ 2 + a = f := by
  obtain ⟨c, hc⟩ := firstResidueMap_surjective k n (residue (firstValuationRing k n) f)
  obtain ⟨r, hr⟩ := scalar_as_surjective c
  obtain ⟨a, ha, _⟩ := henselian_as_lift f (firstResidueMap k n r) (by
    rw [← map_pow, ← map_add, hr, hc])
  exact ⟨a, ha⟩

theorem first_integral_witt_as_surjective :
    Function.Surjective (W₂.artinSchreier (k := firstValuationRing k n)) := by
  intro f
  obtain ⟨a, ha⟩ := first_integral_as_surjective k n (f.coeff 0)
  obtain ⟨b, hb⟩ := first_integral_as_surjective k n (f.coeff 1 + a ^ 2 + a ^ 3)
  refine ⟨W₂.pair a b, ?_⟩
  rw [W₂.artinSchreier_pair]
  apply W₂.ext
  · exact ha
  · simp only [W₂.pair_one_coeff, hb]
    simp [add_left_comm, add_comm, CharTwo.add_cancel_left]

theorem first_integral_witt_class_zero (f : W₂ (firstValuationRing k n)) :
    W₂.classMap (W₂.map (algebraMap (firstValuationRing k n) (FirstExtension k n)) f) = 0 := by
  obtain ⟨a, rfl⟩ := first_integral_witt_as_surjective k n f
  rw [W₂.map_artinSchreier, W₂.classMap_artinSchreier]

theorem first_witt_classes_eq_of_integral_difference (x y : W₂ (FirstExtension k n))
    (f : W₂ (firstValuationRing k n))
    (hf : x - y = W₂.map (algebraMap (firstValuationRing k n) (FirstExtension k n)) f) :
    W₂.classMap x = W₂.classMap y := by
  apply sub_eq_zero.mp
  rw [← map_sub, hf, first_integral_witt_class_zero]

end Suzuki
