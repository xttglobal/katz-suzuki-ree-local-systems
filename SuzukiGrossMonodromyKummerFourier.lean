/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyKummerCharacter
import SuzukiFourierCoverInclusion
import SuzukiGrossMonodromyScaling

/-! The original Airy and normalized descended Fourier systems become
isomorphic on the entire Kummer torus. Ordinary compact pushforward
base change and invariance under an isomorphism over the base are the
two geometric inputs. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Polynomial

variable {R : Type} [CommRing R] [Nontrivial R] [CharP R 2]

abbrev compactWittOne (ℓ : ℕ) [Fact ℓ.Prime] (f : W₂ R[X]) :=
  (smallRelativeCompactificationCohomologyFunctor (K := fourthCoefficientField ℓ)
    (Spec.map (CommRingCat.ofHom (C : R →+* R[X]))) (affineLineCompactification R) 1).obj
      (wittLadicSheaf ℓ f)

local instance wittLaurentCharacteristicTwo (k : Type) [Field k] [CharP k 2] :
    CharP (LaurentPolynomial k) 2 := by
  have hc : Function.LeftInverse (LaurentPolynomial.eval₂ (RingHom.id k) (1 : kˣ))
      (LaurentPolynomial.C (R := k)) := by
    intro x
    simp
  exact charP_of_injective_ringHom hc.injective 2

/-- Compact-support base change along the Laurent evaluation from the
finite-type parameter torus to the affine parameter line. -/
def WittCompactBaseChange (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ {k : Type} [Field k] [CharP k 2] (a : LaurentPolynomial k) (f : W₂ k[X][X]),
    let p := Polynomial.eval₂RingHom LaurentPolynomial.C a
    Nonempty (((largeCoefficientPullback (fourthCoefficientField ℓ) (Spec.map (CommRingCat.ofHom p))).obj
      (CoverInclusion.V f ℓ)) ≅ compactWittOne ℓ (W₂.map (Polynomial.mapRingHom p) f))

/-- Compact pushforward on the Laurent parameter torus is invariant
under the affine scaling of the integration line over that torus. -/
def WittCompactScaleInvariance (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ {k : Type} [Field k] [CharP k 2]
    (a : (LaurentPolynomial k)ˣ) (f g : W₂ (LaurentPolynomial k)[X]),
    (pullbackLiftedCoefficientModule (fourthCoefficientField ℓ)
      (Spec.map (CommRingCat.ofHom (scaleIntegration a).toRingHom))
      (wittLadicSheaf ℓ f) ≅ liftCoefficientModule (wittLadicSheaf ℓ g)) →
    Nonempty (compactWittOne ℓ f ≅ compactWittOne ℓ g)

variable (k : Type) [Field k] [CharP k 2] [IsAlgClosed k]
local notation "L" => LaurentPolynomial k
local notation "c" => LaurentPolynomial.C (R := k)

abbrev wittLaurentParameter (x : L) : Spec (.of L) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom c x))

/-- The parameter of the descended system on the Kummer source, by the
power, normalization and relative Frobenius maps. -/
theorem normalizedKummerDescendedMap (n : ℕ) (κ : kˣ) :
    laurentPowerSchemeMap k (e n) ≫ laurentScaleSchemeMap κ⁻¹ ≫
      laurentPowerSchemeMap k (h n) ≫ affineInclusion k =
    wittLaurentParameter k
      (↑((Units.map (c).toMonoidHom κ⁻¹ * laurentPowerVariableUnit k ^ e n) ^ h n) : L) := by
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro x
    simp [laurentScaleRingHom, laurentPowerRingHom]
  · simp only [RingHom.comp_apply, Polynomial.toLaurent_X, laurentPowerRingHom_variable,
      map_pow, laurentScaleRingHom, LaurentPolynomial.eval₂_T, zpow_one, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.coe_map, Polynomial.eval₂_X, map_mul]
    simp [laurentPowerRingHom, laurentPowerVariableUnit]

/-- The original parameter on the filled inverse Kummer affine line. -/
def affineKummerOriginalMap (n : ℕ) (γ : kˣ) : Spec (.of k[X]) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom C (C (γ : k) * X ^ h n)))

/-- The original-family parameter restricts from the affine line pointed
by `b⁻¹`, via scaling and the relative Frobenius. -/
theorem normalizedKummerOriginalMap (n : ℕ) (γ : kˣ) :
    wittLaurentParameter k (↑((laurentPowerVariableUnit k)⁻¹) : L) ≫
      affineKummerOriginalMap k n γ =
      wittLaurentParameter k (↑(Units.map (c).toMonoidHom γ *
        (laurentPowerVariableUnit k)⁻¹ ^ h n) : L) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro x
    simp
  · simp

/-- The full relative Fourier sheaves agree on the normalized Kummer
torus. The original parameter is `γ b⁻ʰ`, with `b` the Kummer
coordinate, so filling the tame point amounts to adjoining
`b⁻¹ = 0` on the original affine line. -/
theorem normalizedKummerFourierIso (n ℓ : ℕ) [Fact ℓ.Prime] (κ : kˣ)
    (baseChange : WittCompactBaseChange ℓ) (scale : WittCompactScaleInvariance ℓ) :
    ∃ γ : kˣ,
      let b := laurentPowerVariableUnit k
      let a : Lˣ := Units.map (c).toMonoidHom γ * b⁻¹ ^ h n
      let z : Lˣ := (Units.map (c).toMonoidHom κ⁻¹ * b ^ e n) ^ h n
      Nonempty (((largeCoefficientPullback (fourthCoefficientField ℓ) (wittLaurentParameter k (z : L))).obj
        (CoverInclusion.V (DescendedFibre.family (k := k) n) ℓ)) ≅
        ((largeCoefficientPullback (fourthCoefficientField ℓ) (wittLaurentParameter k (a : L))).obj
          (CoverInclusion.V (actualAiryFamilyPhase (K := k) n) ℓ))) := by
  obtain ⟨γ, iso⟩ := normalizedKummerCharacterIso k n ℓ κ
  refine ⟨γ, ?_⟩
  let b := laurentPowerVariableUnit k
  let a : Lˣ := Units.map (c).toMonoidHom γ * b⁻¹ ^ h n
  let z : Lˣ := (Units.map (c).toMonoidHom κ⁻¹ * b ^ e n) ^ h n
  let p := Polynomial.eval₂RingHom c (z : L)
  let q := Polynomial.eval₂RingHom c (a : L)
  let f := DescendedFibre.family (k := k) n
  let g := actualAiryFamilyPhase (K := k) n
  obtain ⟨χ⟩ := iso
  obtain ⟨left⟩ := baseChange (z : L) f
  obtain ⟨right⟩ := baseChange (a : L) g
  obtain ⟨middle⟩ := scale a (W₂.map (Polynomial.mapRingHom p) f)
    (W₂.map (Polynomial.mapRingHom q) g) χ
  exact ⟨left ≪≫ middle ≪≫ right.symm⟩

/-- The comparison on the Kummer torus, written using the cover map
followed by the Gross normalization on the left, and inclusion of the
inverse affine line followed by a relative power and scaling on the
right. -/
abbrev NormalizedKummerFourierIsoAt (n ℓ : ℕ) [Fact ℓ.Prime] (κ γ : kˣ) :=
  ((largeCoefficientPullback (fourthCoefficientField ℓ)
    (laurentPowerSchemeMap k (e n) ≫ laurentScaleSchemeMap κ⁻¹ ≫
      laurentPowerSchemeMap k (h n) ≫ affineInclusion k)).obj
        (CoverInclusion.V (DescendedFibre.family (k := k) n) ℓ)) ≅
    ((largeCoefficientPullback (fourthCoefficientField ℓ)
      (wittLaurentParameter k (↑((laurentPowerVariableUnit k)⁻¹) : L) ≫
        affineKummerOriginalMap k n γ)).obj
          (CoverInclusion.V (actualAiryFamilyPhase (K := k) n) ℓ))

theorem normalizedKummerFourierIso_actualMaps (n ℓ : ℕ) [Fact ℓ.Prime] (κ : kˣ)
    (baseChange : WittCompactBaseChange ℓ) (scale : WittCompactScaleInvariance ℓ) :
    ∃ γ : kˣ, Nonempty (NormalizedKummerFourierIsoAt k n ℓ κ γ) := by
  obtain ⟨γ, iso⟩ := normalizedKummerFourierIso k n ℓ κ baseChange scale
  refine ⟨γ, ?_⟩
  unfold NormalizedKummerFourierIsoAt
  rw [normalizedKummerDescendedMap, normalizedKummerOriginalMap]
  exact iso

end Suzuki.GrossMonodromy
