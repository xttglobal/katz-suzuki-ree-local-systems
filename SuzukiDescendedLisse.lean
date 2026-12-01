/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiPointedAffineStalks
import SuzukiGrossMonodromyKummerSubgroup
import SuzukiGrossMonodromyKummerFourier
import SuzukiGrossMonodromyRadicial

/-! Lissity of the descended sheaf follows from the original Airy sheaf
along the finite étale Kummer cover and the radicial coordinate change.
The absolute Frobenius input is topological invariance of the étale
topos for lisse coefficients (SGA 4 VIII, 1.1, Stacks 04DY). -/
noncomputable section
namespace Suzuki.GrossMonodromy
open Ladic Katz AlgebraicGeometry CategoryTheory
open scoped Padic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def FrobeniusReflectsLisse (E : Type) [NormedField E] : Prop :=
  ∀ {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (m : ℕ)
    (A : SheafOfModules (largeCoefficientRing (Spec (.of R)) E)) (d : ℕ),
    IsLisseOfRank ((largeCoefficientPullback E
      (Spec.map (CommRingCat.ofHom (iterateFrobenius R p m)))).obj A) d → IsLisseOfRank A d

private theorem twoFactors_reflect_lisse {R S E : Type} [CommRing R] [CommRing S] [NormedField E]
    (ℓ : ℕ) [Fact ℓ.Prime] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    (std : PointedLisseFunctoriality ℓ E) (reflects : FrobeniusReflectsLisse E)
    (p : ℕ) [Fact p.Prime] [CharP R p] (m : ℕ) (f : R →+* S) (g : S →+* R)
    (fg : g.comp f = iterateFrobenius R p m)
    (A : SheafOfModules (largeCoefficientRing (Spec (.of R)) E)) (d : ℕ)
    (lisse : IsLisseOfRank ((largeCoefficientPullback E (Spec.map (CommRingCat.ofHom f))).obj A) d) :
    IsLisseOfRank A d := by
  apply reflects p m A d
  let F := Spec.map (CommRingCat.ofHom f)
  let G := Spec.map (CommRingCat.ofHom g)
  have eq : G ≫ F = Spec.map (CommRingCat.ofHom (iterateFrobenius R p m)) := by
    rw [← fg]
    exact (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm
  rw [← eq]
  exact isLisseOfRank_of_iso ((largeCoefficientPullbackCompIso E G F).app A) (std.pullLisse G _ d lisse)

local notation "K₀" => GeometricConstants
local instance : CharP (LaurentPolynomial K₀) 2 :=
  charP_of_injective_ringHom (LaurentPolynomial.C : K₀ →+* LaurentPolynomial K₀).injective 2

variable (n ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)]
  (std : PointedLisseFunctoriality ℓ (fourthCoefficientField ℓ))
  (reflects : FrobeniusReflectsLisse (fourthCoefficientField ℓ))
local notation "T" => fourthCoefficientField ℓ

include std reflects in
theorem katzDescendedOpen_lisse
    (lisseA : IsLisseOfRank (katzOriginalAirySheaf (k := K₀) n ℓ) (D n))
    (baseChange : WittCompactBaseChange ℓ) (scale : WittCompactScaleInvariance ℓ) :
    IsLisseOfRank ((largeCoefficientPullback T (affineInclusion K₀)).obj
      (CoverInclusion.V (DescendedFibre.family (k := K₀) n) ℓ)) (D n) := by
  let A := CoverInclusion.V (DescendedFibre.family (k := K₀) n) ℓ
  let B := katzOriginalAirySheaf (k := K₀) n ℓ
  let j := affineInclusion K₀
  let F := grossToDescendedSchemeMap n (1 : K₀ˣ)
  let P := (kummerCover K₀ n).hom
  obtain ⟨γ,⟨e⟩⟩ := normalizedKummerFourierIso_actualMaps K₀ n ℓ 1 baseChange scale
  let H := inverseKummerAffineInclusion K₀ ≫ affineKummerOriginalMap K₀ n γ
  have eq : (largeCoefficientPullback T (P ≫ F ≫ j)).obj A ≅ (largeCoefficientPullback T H).obj B := by
    simpa only [NormalizedKummerFourierIsoAt, P, F, H, A, B, j, katzOriginalAirySheaf, kummerCover, inverseKummerAffineInclusion, grossToDescendedSchemeMap, Category.assoc] using! e
  have iteration : (largeCoefficientPullback T P).obj
      ((largeCoefficientPullback T F).obj ((largeCoefficientPullback T j).obj A)) ≅
      (largeCoefficientPullback T (P ≫ F ≫ j)).obj A :=
    (largeCoefficientPullback T P).mapIso ((largeCoefficientPullbackCompIso T F j).app A) ≪≫
      (largeCoefficientPullbackCompIso T P (F ≫ j)).app A
  letI : Etale P := (kummerCover K₀ n).prop.2
  letI : Surjective P := laurentPowerSchemeMap_surjective K₀ _ (e_pos n)
  have lisseF := std.descendLisse P _ (D n)
    (isLisseOfRank_of_iso (iteration ≪≫ eq).symm (std.pullLisse H B _ lisseA))
  let f := (laurentScaleRingHom (1 : K₀ˣ)⁻¹).comp (laurentPowerRingHom K₀ (h n))
  let g := (coefficientFrobenius (k := K₀) n).comp (laurentScaleRingHom (1 : K₀ˣ))
  have map : F = Spec.map (CommRingCat.ofHom f) := (Spec.map_comp _ _).symm
  rw [map] at lisseF
  exact twoFactors_reflect_lisse ℓ std reflects 2 n f g (laurentFrobeniusFactors n 1).2 _ _ lisseF

end Suzuki.GrossMonodromy
