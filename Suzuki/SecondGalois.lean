/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.SecondTranslation

/-! The full Galois group of the constructed two-stage local field is
the Suzuki 2-group of order q². Pullback of coordinates reverses the
point-action product, so the group isomorphism uses inverse point labels.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ) (c : SuzukiField n →+* k)

theorem secondTranslationHom_zero :
    secondTranslationHom k n c 0 0 = AlgHom.id (LaurentSeries k) (SecondExtension k n) := by
  apply second_algHom_ext k n c
  · simp [secondTranslationHom_R]
  · simp [secondTranslationHom_Z, zero_pow (h_pos n).ne']

theorem secondTranslationHom_comp (a b r t : SuzukiField n) :
    (secondTranslationHom k n c a b).comp (secondTranslationHom k n c r t) =
      secondTranslationHom k n c (a + r) (b + t + r ^ h n * a) := by
  apply second_algHom_ext k n c
  · simp [AlgHom.comp_apply, secondTranslationHom_R, secondTranslationHom_constants, add_assoc]
  · simp only [AlgHom.comp_apply, secondTranslationHom_Z, map_add, map_mul, map_pow,
      secondTranslationHom_R, secondTranslationHom_constants, add_pow_h]
    ring

theorem secondTranslationHom_inverse_right (a b : SuzukiField n) :
    (secondTranslationHom k n c a b).comp (secondTranslationHom k n c a (b + a ^ h n * a)) =
      AlgHom.id (LaurentSeries k) (SecondExtension k n) := by
  rw [secondTranslationHom_comp]
  simp only [CharTwo.add_self_eq_zero, CharTwo.add_cancel_left]
  exact secondTranslationHom_zero k n c

theorem secondTranslationHom_inverse_left (a b : SuzukiField n) :
    (secondTranslationHom k n c a (b + a ^ h n * a)).comp (secondTranslationHom k n c a b) =
      AlgHom.id (LaurentSeries k) (SecondExtension k n) := by
  rw [secondTranslationHom_comp, CharTwo.add_self_eq_zero,
    add_assoc (b + a ^ h n * a) b (a ^ h n * a), CharTwo.add_self_eq_zero]
  exact secondTranslationHom_zero k n c

noncomputable def secondTranslation (a b : SuzukiField n) :
    SecondExtension k n ≃ₐ[LaurentSeries k] SecondExtension k n :=
  AlgEquiv.ofAlgHom (secondTranslationHom k n c a b)
    (secondTranslationHom k n c a (b + a ^ h n * a))
    (secondTranslationHom_inverse_right k n c a b) (secondTranslationHom_inverse_left k n c a b)

theorem secondTranslation_R (a b : SuzukiField n) :
    secondTranslation k n c a b (secondR k n) = secondR k n + secondConstants k n c a :=
  secondTranslationHom_R k n c a b

theorem secondTranslation_Z (a b : SuzukiField n) :
    secondTranslation k n c a b (secondZ k n) =
      secondZ k n + secondConstants k n c a ^ h n * secondR k n + secondConstants k n c b :=
  secondTranslationHom_Z k n c a b

theorem secondTranslation_constants (a b r : SuzukiField n) :
    secondTranslation k n c a b (secondConstants k n c r) = secondConstants k n c r :=
  secondTranslationHom_constants k n c a b r

theorem secondTranslation_first (a b : SuzukiField n) (x : FirstExtension k n) :
    secondTranslation k n c a b (algebraMap (FirstExtension k n) (SecondExtension k n) x) =
      algebraMap (FirstExtension k n) (SecondExtension k n) (firstTranslation k n c a x) :=
  secondTranslationHom_first k n c a b x

theorem secondTranslation_zero : secondTranslation k n c 0 0 = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact secondTranslationHom_zero k n c

theorem secondTranslation_mul (a b r t : SuzukiField n) :
    secondTranslation k n c a b * secondTranslation k n c r t =
      secondTranslation k n c (a + r) (b + t + r ^ h n * a) := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact secondTranslationHom_comp k n c a b r t

noncomputable def secondTowerTranslation (g : TwoGroup n (SuzukiField n)) :
    SecondExtension k n ≃ₐ[LaurentSeries k] SecondExtension k n := secondTranslation k n c g.a g.b

theorem secondTowerTranslation_mul (g f : TwoGroup n (SuzukiField n)) :
    secondTowerTranslation k n c (g * f) = secondTowerTranslation k n c f * secondTowerTranslation k n c g := by
  unfold secondTowerTranslation
  rw [secondTranslation_mul]
  congr 1
  · exact add_comm _ _
  · simp only [TwoGroup.mul_b]
    ring

theorem secondTowerTranslation_injective : Function.Injective (secondTowerTranslation k n c) := by
  intro g f hgf
  have hR := congrArg (fun σ : SecondExtension k n ≃ₐ[LaurentSeries k] SecondExtension k n => σ (secondR k n)) hgf
  have hZ := congrArg (fun σ : SecondExtension k n ≃ₐ[LaurentSeries k] SecondExtension k n => σ (secondZ k n)) hgf
  change secondTranslation k n c g.a g.b (secondR k n) = secondTranslation k n c f.a f.b (secondR k n) at hR
  change secondTranslation k n c g.a g.b (secondZ k n) = secondTranslation k n c f.a f.b (secondZ k n) at hZ
  rw [secondTranslation_R, secondTranslation_R] at hR
  have ha := (secondConstants k n c).injective (add_left_cancel hR)
  rw [secondTranslation_Z, secondTranslation_Z, ha] at hZ
  exact TwoGroup.ext ha ((secondConstants k n c).injective (add_left_cancel hZ))

noncomputable def secondGaloisGroupHom :
    TwoGroup n (SuzukiField n) →* (SecondExtension k n ≃ₐ[LaurentSeries k] SecondExtension k n) where
  toFun g := secondTowerTranslation k n c g⁻¹
  map_one' := by simpa [secondTowerTranslation] using secondTranslation_zero k n c
  map_mul' g f := by rw [mul_inv_rev, secondTowerTranslation_mul]

theorem secondGaloisGroupHom_injective : Function.Injective (secondGaloisGroupHom k n c) := by
  intro g f hgf
  exact inv_injective (secondTowerTranslation_injective k n c hgf)

include c in
theorem secondExtension_aut_card :
    Nat.card (SecondExtension k n ≃ₐ[LaurentSeries k] SecondExtension k n) = q n ^ 2 := by
  apply le_antisymm
  · simpa only [Nat.card_eq_fintype_card, secondExtension_finrank k n c] using
      (AlgEquiv.card_le (F := LaurentSeries k) (K := SecondExtension k n))
  · rw [← twoGroup_card n]
    exact Nat.card_le_card_of_injective _ (secondGaloisGroupHom_injective k n c)

include c in
theorem secondExtension_isGalois : IsGalois (LaurentSeries k) (SecondExtension k n) := by
  apply IsGalois.of_card_aut_eq_finrank
  rw [secondExtension_aut_card k n c, secondExtension_finrank k n c]

theorem secondGaloisGroupHom_bijective : Function.Bijective (secondGaloisGroupHom k n c) := by
  letI : Finite (TwoGroup n (SuzukiField n)) :=
    Finite.of_equiv (SuzukiField n × SuzukiField n) TwoGroup.equivProd.symm
  apply (secondGaloisGroupHom_injective k n c).bijective_of_nat_card_le
  rw [secondExtension_aut_card k n c, twoGroup_card]

/-- An isomorphism with the full automorphism group of the local tower. -/
noncomputable def secondGaloisEquiv :
    TwoGroup n (SuzukiField n) ≃* (SecondExtension k n ≃ₐ[LaurentSeries k] SecondExtension k n) :=
  MulEquiv.ofBijective (secondGaloisGroupHom k n c) (secondGaloisGroupHom_bijective k n c)

theorem secondGaloisEquiv_apply_R (g : TwoGroup n (SuzukiField n)) :
    secondGaloisEquiv k n c g (secondR k n) = secondR k n + secondConstants k n c g.a :=
  secondTranslation_R k n c g⁻¹.a g⁻¹.b

theorem secondGaloisEquiv_apply_Z (g : TwoGroup n (SuzukiField n)) :
    secondGaloisEquiv k n c g (secondZ k n) = secondZ k n +
      secondConstants k n c g.a ^ h n * secondR k n + secondConstants k n c (g.b + g.a ^ h n * g.a) :=
  secondTranslation_Z k n c g⁻¹.a g⁻¹.b

theorem secondGaloisEquiv_apply_first (g : TwoGroup n (SuzukiField n)) (x : FirstExtension k n) :
    secondGaloisEquiv k n c g (algebraMap (FirstExtension k n) (SecondExtension k n) x) =
      algebraMap (FirstExtension k n) (SecondExtension k n) (firstTranslation k n c g.a x) :=
  secondTranslation_first k n c g⁻¹.a g⁻¹.b x

theorem secondGaloisEquiv_fixes_first_iff (g : TwoGroup n (SuzukiField n)) :
    (∀ x : FirstExtension k n,
      secondGaloisEquiv k n c g (algebraMap (FirstExtension k n) (SecondExtension k n) x) =
        algebraMap (FirstExtension k n) (SecondExtension k n) x) ↔ g.a = 0 := by
  constructor
  · intro hfix
    have hR := hfix (firstR k n)
    change secondGaloisEquiv k n c g (secondR k n) = secondR k n at hR
    rw [secondGaloisEquiv_apply_R] at hR
    apply (secondConstants k n c).injective
    rw [map_zero]
    exact add_left_cancel (hR.trans (add_zero _).symm)
  · intro ha x
    rw [secondGaloisEquiv_apply_first, ha, firstTranslation_zero]
    rfl

instance geometricSecondExtension_isGalois :
    IsGalois GeometricLocalField (SecondExtension GeometricConstants n) :=
  secondExtension_isGalois GeometricConstants n (geometricFiniteEmbedding n)

noncomputable def geometricSecondGaloisEquiv :
    TwoGroup n (SuzukiField n) ≃*
      (SecondExtension GeometricConstants n ≃ₐ[GeometricLocalField] SecondExtension GeometricConstants n) :=
  secondGaloisEquiv GeometricConstants n (geometricFiniteEmbedding n)

end Suzuki
