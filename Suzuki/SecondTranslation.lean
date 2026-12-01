/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.SecondExtension
import Suzuki.AdditiveFieldPresentation

/-! Field homomorphisms of the second tower with the prescribed images of
R and Z. The quotient presentation discharges the existence of these
maps, rather than merely checking identities on pairs of points.
-/

namespace Suzuki

open Polynomial

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ) (c : SuzukiField n →+* k)

noncomputable def secondConstants : SuzukiField n →+* SecondExtension k n :=
  additiveSplittingConstants (FirstExtension k n) n (secondParameter k n) (firstConstants k n c)

include c in
theorem secondZ_minpoly :
    minpoly (FirstExtension k n) (secondZ k n) = additiveTowerPolynomial n (secondParameter k n) :=
  additiveSplittingRoot_minpoly (FirstExtension k n) n (secondParameter k n) (firstConstants k n c)
    (fun z hz => first_central_character_nontrivial k n c z hz)

include c in
theorem secondPolynomial_irreducible : Irreducible (additiveTowerPolynomial n (secondParameter k n)) :=
  additiveTowerPolynomial_irreducible_of_characters (FirstExtension k n) n (secondParameter k n)
    (firstConstants k n c) (fun z hz => first_central_character_nontrivial k n c z hz)

omit [CharP k 2] in
theorem secondConstants_pow_q (a : SuzukiField n) :
    secondConstants k n c a ^ q n = secondConstants k n c a := by
  rw [← map_pow, field_pow_q]

noncomputable def secondPresentation :
    AdjoinRoot (additiveTowerPolynomial n (secondParameter k n)) ≃ₐ[FirstExtension k n] SecondExtension k n :=
  additiveSplittingPresentation (FirstExtension k n) n (secondParameter k n) (firstConstants k n c)
    (fun z hz => first_central_character_nontrivial k n c z hz)

theorem secondPresentation_root :
    secondPresentation k n c (AdjoinRoot.root (additiveTowerPolynomial n (secondParameter k n))) =
      secondZ k n := additiveSplittingPresentation_root ..

theorem secondPresentation_symm_root :
    (secondPresentation k n c).symm (secondZ k n) =
      AdjoinRoot.root (additiveTowerPolynomial n (secondParameter k n)) :=
  additiveSplittingPresentation_symm_root ..

include c in
theorem second_algHom_ext {M : Type*} [CommRing M] [Algebra (LaurentSeries k) M]
    {f g : SecondExtension k n →ₐ[LaurentSeries k] M}
    (hR : f (secondR k n) = g (secondR k n)) (hZ : f (secondZ k n) = g (secondZ k n)) : f = g := by
  have hc : f.comp (IsScalarTower.toAlgHom (LaurentSeries k) (FirstExtension k n) (SecondExtension k n)) =
      g.comp (IsScalarTower.toAlgHom (LaurentSeries k) (FirstExtension k n) (SecondExtension k n)) :=
    firstR_algHom_ext k n hR
  let e := (secondPresentation k n c).restrictScalars (LaurentSeries k)
  have he : f.comp e.toAlgHom = g.comp e.toAlgHom := by
    apply AdjoinRoot.algHom_ext'
    · apply AlgHom.ext
      intro x
      change f (secondPresentation k n c (algebraMap _ _ x)) = g (secondPresentation k n c (algebraMap _ _ x))
      rw [(secondPresentation k n c).commutes]
      exact DFunLike.congr_fun hc x
    · change f (secondPresentation k n c _) = g (secondPresentation k n c _)
      rw [secondPresentation_root]
      exact hZ
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  exact DFunLike.congr_fun he y

noncomputable def secondTranslationCoefficient (a : SuzukiField n) :
    FirstExtension k n →ₐ[LaurentSeries k] SecondExtension k n :=
  (IsScalarTower.toAlgHom (LaurentSeries k) (FirstExtension k n) (SecondExtension k n)).comp
    (firstTranslation k n c a).toAlgHom

theorem secondTranslationCoefficient_R (a : SuzukiField n) :
    secondTranslationCoefficient k n c a (firstR k n) = secondR k n + secondConstants k n c a := by
  change algebraMap _ _ (firstTranslation k n c a (firstR k n)) = _
  rw [firstTranslation_R, map_add]
  rfl

theorem secondTranslationCoefficient_parameter (a : SuzukiField n) :
    secondTranslationCoefficient k n c a (secondParameter k n) =
      (secondR k n + secondConstants k n c a) ^ h n * secondS k n := by
  change secondTranslationCoefficient k n c a
    (firstR k n ^ h n * algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)) = _
  rw [map_mul, map_pow, secondTranslationCoefficient_R]
  rw [(secondTranslationCoefficient k n c a).commutes]
  rfl

noncomputable def secondTranslationImage (a b : SuzukiField n) : SecondExtension k n :=
  secondZ k n + secondConstants k n c a ^ h n * secondR k n + secondConstants k n c b

theorem secondTranslationImage_eval (a b : SuzukiField n) :
    (additiveTowerPolynomial n (secondParameter k n)).eval₂
      (secondTranslationCoefficient k n c a) (secondTranslationImage k n c a b) = 0 := by
  have he := second_equation_translate n (secondR k n) (secondZ k n) (secondS k n)
    (secondConstants k n c a) (secondConstants k n c b)
    (secondR_equation k n) (secondZ_equation k n)
    (secondConstants_pow_q k n c a) (secondConstants_pow_q k n c b)
  simp only [additiveTowerPolynomial, eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
  rw [← add_assoc]
  change secondTranslationImage k n c a b ^ q n + secondTranslationImage k n c a b +
    secondTranslationCoefficient k n c a (secondParameter k n) = 0
  rw [secondTranslationCoefficient_parameter]
  change (secondZ k n + secondConstants k n c a ^ h n * secondR k n + secondConstants k n c b) ^ q n +
    (secondZ k n + secondConstants k n c a ^ h n * secondR k n + secondConstants k n c b) + _ = 0
  rw [he, CharTwo.add_self_eq_zero]

noncomputable def secondTranslationHom (a b : SuzukiField n) :
    SecondExtension k n →ₐ[LaurentSeries k] SecondExtension k n :=
  (AdjoinRoot.liftAlgHom _ (secondTranslationCoefficient k n c a)
    (secondTranslationImage k n c a b) (secondTranslationImage_eval k n c a b)).comp
    ((secondPresentation k n c).symm.restrictScalars (LaurentSeries k)).toAlgHom

theorem secondTranslationHom_first (a b : SuzukiField n) (x : FirstExtension k n) :
    secondTranslationHom k n c a b (algebraMap (FirstExtension k n) (SecondExtension k n) x) =
      secondTranslationCoefficient k n c a x := by
  change AdjoinRoot.liftAlgHom _ _ _ (secondTranslationImage_eval k n c a b)
    ((secondPresentation k n c).symm (algebraMap _ _ x)) = _
  rw [(secondPresentation k n c).symm.commutes]
  exact AdjoinRoot.liftAlgHom_of _ _ _ _ _

theorem secondTranslationHom_R (a b : SuzukiField n) :
    secondTranslationHom k n c a b (secondR k n) = secondR k n + secondConstants k n c a := by
  rw [secondR, secondTranslationHom_first, secondTranslationCoefficient_R]
  rfl

theorem secondTranslationHom_Z (a b : SuzukiField n) :
    secondTranslationHom k n c a b (secondZ k n) =
      secondZ k n + secondConstants k n c a ^ h n * secondR k n + secondConstants k n c b := by
  change AdjoinRoot.liftAlgHom _ _ _ (secondTranslationImage_eval k n c a b)
    ((secondPresentation k n c).symm (secondZ k n)) = _
  rw [secondPresentation_symm_root, AdjoinRoot.liftAlgHom_root]
  rfl

theorem secondTranslationHom_constants (a b r : SuzukiField n) :
    secondTranslationHom k n c a b (secondConstants k n c r) = secondConstants k n c r :=
  (secondTranslationHom k n c a b).commutes (algebraMap k (LaurentSeries k) (c r))

end Suzuki
