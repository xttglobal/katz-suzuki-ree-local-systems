/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.SecondResidue
import Suzuki.WittChartBaseChange

/-! Lift positive polynomial Witt errors into the second valuation ring.
Their reduction to the proved residue field is exactly zero.
-/

namespace Suzuki

open Polynomial IsLocalRing

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ) (c : SuzukiField n →+* k)

instance secondValuationRing_charP : CharP (secondValuationRing k n) 2 :=
  (algebraMap (secondValuationRing k n) (SecondExtension k n)).charP Subtype.val_injective 2

noncomputable def secondResidueProjection : secondValuationRing k n →+* k :=
  (secondResidueEquiv k n c).symm.toRingHom.comp (residue (secondValuationRing k n))

theorem secondResidueProjection_eq_zero (x : secondValuationRing k n) :
    secondResidueProjection k n c x = 0 ↔ x ∈ maximalIdeal (secondValuationRing k n) := by
  change (secondResidueEquiv k n c).symm (residue (secondValuationRing k n) x) = 0 ↔ _
  rw [map_eq_zero, residue_eq_zero_iff]

@[simp] theorem secondResidueProjection_constant (x : k) :
    secondResidueProjection k n c (secondConstantIntegralMap k n x) = x := by
  change (secondResidueEquiv k n c).symm (secondResidueEquiv k n c x) = x
  exact (secondResidueEquiv k n c).symm_apply_apply x

omit [CharP k 2] in
theorem secondConstantIntegralMap_coe (x : k) :
    algebraMap (secondValuationRing k n) (SecondExtension k n) (secondConstantIntegralMap k n x) =
      algebraMap k (SecondExtension k n) x := by
  rfl

theorem second_positive_polynomial_lift (p : (SecondExtension k n)[X])
    (hp : ∀ j : ℕ, secondValuation k n (p.coeff j) < 1) :
    ∃ f : (secondValuationRing k n)[X],
      f.map (algebraMap (secondValuationRing k n) (SecondExtension k n)) = p ∧
        f.map (secondResidueProjection k n c) = 0 := by
  let ι := algebraMap (secondValuationRing k n) (SecondExtension k n)
  obtain ⟨f, hf⟩ : ∃ f : (secondValuationRing k n)[X], f.map ι = p := by
    apply (lifts_iff_set_range p).mp
    rw [lifts_iff_coeff_lifts]
    intro j
    exact ⟨⟨p.coeff j, ((secondValuationRing k n).valuation_le_one_iff _).mp (hp j).le⟩, rfl⟩
  refine ⟨f, hf, ?_⟩
  ext j
  rw [coeff_map, coeff_zero]
  apply (secondResidueProjection_eq_zero k n c _).mpr
  apply ((secondValuationRing k n).valuation_lt_one_iff _).mpr
  change secondValuation k n (ι (f.coeff j)) < 1
  rw [← coeff_map, hf]
  exact hp j

theorem second_positive_witt_polynomial_lift (E : W₂ ((SecondExtension k n)[X]))
    (hE : ∀ i : Fin 2, ∀ j : ℕ, secondValuation k n ((E.coeff i).coeff j) < 1) :
    ∃ F : W₂ ((secondValuationRing k n)[X]),
      W₂.map (Polynomial.mapRingHom (algebraMap (secondValuationRing k n) (SecondExtension k n))) F = E ∧
        W₂.map (Polynomial.mapRingHom (secondResidueProjection k n c)) F = 0 := by
  obtain ⟨f₀, h₀, hr₀⟩ := second_positive_polynomial_lift k n c (E.coeff 0) (hE 0)
  obtain ⟨f₁, h₁, hr₁⟩ := second_positive_polynomial_lift k n c (E.coeff 1) (hE 1)
  refine ⟨W₂.pair f₀ f₁, ?_, ?_⟩
  · rw [W₂.map_pair, Polynomial.coe_mapRingHom, h₀, h₁]
    exact (W₂.eq_pair E).symm
  · rw [W₂.map_pair, Polynomial.coe_mapRingHom, hr₀, hr₁, W₂.pair_zero]

end Suzuki
