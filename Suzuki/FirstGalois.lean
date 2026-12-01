/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstExtension
import Mathlib.FieldTheory.Galois.Basic

/-! Translation automorphisms of the constructed first local extension.
The finite constant field is embedded explicitly; the geometric specialization
constructs this embedding using the algebraic closure of F₂.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ)

noncomputable def firstConstants (c : SuzukiField n →+* k) : SuzukiField n →+* FirstExtension k n :=
  ((algebraMap (LaurentSeries k) (FirstExtension k n)).comp (algebraMap k (LaurentSeries k))).comp c

omit [CharP k 2] in
theorem firstConstants_pow_q (c : SuzukiField n →+* k) (a : SuzukiField n) :
    firstConstants k n c a ^ q n = firstConstants k n c a := by
  rw [← map_pow, field_pow_q]

omit [CharP k 2] in
theorem firstR_algHom_ext {S : Type*} [Semiring S] [Algebra (LaurentSeries k) S]
    {f g : FirstExtension k n →ₐ[LaurentSeries k] S}
    (hh : f (firstR k n) = g (firstR k n)) : f = g :=
  (firstPowerBasis k n).algHom_ext (by simpa only [firstPowerBasis_gen] using hh)

theorem firstR_translate_aeval (c : SuzukiField n →+* k) (a : SuzukiField n) :
    Polynomial.aeval (firstR k n + firstConstants k n c a)
      (minpoly (LaurentSeries k) (firstPowerBasis k n).gen) = 0 := by
  rw [firstPowerBasis_gen, firstR_minpoly, additiveTowerPolynomial_aeval,
    first_equation_translate n _ _ (firstConstants_pow_q k n c a),
    firstR_equation, CharTwo.add_self_eq_zero]

noncomputable def firstTranslationHom (c : SuzukiField n →+* k) (a : SuzukiField n) :
    FirstExtension k n →ₐ[LaurentSeries k] FirstExtension k n :=
  (firstPowerBasis k n).lift (firstR k n + firstConstants k n c a) (firstR_translate_aeval k n c a)

theorem firstTranslationHom_R (c : SuzukiField n →+* k) (a : SuzukiField n) :
    firstTranslationHom k n c a (firstR k n) = firstR k n + firstConstants k n c a := by
  exact (firstPowerBasis k n).lift_gen _ _

theorem firstTranslationHom_constants (c : SuzukiField n →+* k) (a b : SuzukiField n) :
    firstTranslationHom k n c a (firstConstants k n c b) = firstConstants k n c b := by
  exact (firstTranslationHom k n c a).commutes _

theorem firstTranslationHom_involution (c : SuzukiField n →+* k) (a : SuzukiField n) :
    (firstTranslationHom k n c a).comp (firstTranslationHom k n c a) =
      AlgHom.id (LaurentSeries k) (FirstExtension k n) := by
  apply firstR_algHom_ext
  simp [AlgHom.comp_apply, firstTranslationHom_R, firstTranslationHom_constants,
    CharTwo.add_cancel_right]

noncomputable def firstTranslation (c : SuzukiField n →+* k) (a : SuzukiField n) :
    FirstExtension k n ≃ₐ[LaurentSeries k] FirstExtension k n :=
  AlgEquiv.ofAlgHom (firstTranslationHom k n c a) (firstTranslationHom k n c a)
    (firstTranslationHom_involution k n c a) (firstTranslationHom_involution k n c a)

theorem firstTranslation_R (c : SuzukiField n →+* k) (a : SuzukiField n) :
    firstTranslation k n c a (firstR k n) = firstR k n + firstConstants k n c a :=
  firstTranslationHom_R k n c a

theorem firstTranslation_injective (c : SuzukiField n →+* k) :
    Function.Injective (firstTranslation k n c) := by
  intro a b hab
  have hh := congrArg (fun f : FirstExtension k n ≃ₐ[LaurentSeries k] FirstExtension k n =>
    f (firstR k n)) hab
  rw [firstTranslation_R, firstTranslation_R] at hh
  exact (firstConstants k n c).injective (add_left_cancel hh)

theorem firstExtension_aut_card (c : SuzukiField n →+* k) :
    Nat.card (FirstExtension k n ≃ₐ[LaurentSeries k] FirstExtension k n) = q n := by
  apply le_antisymm
  · simpa only [Nat.card_eq_fintype_card, firstExtension_finrank] using
      (AlgEquiv.card_le (F := LaurentSeries k) (K := FirstExtension k n))
  · rw [← field_card n]
    exact Nat.card_le_card_of_injective _ (firstTranslation_injective k n c)

theorem firstExtension_isGalois (c : SuzukiField n →+* k) :
    IsGalois (LaurentSeries k) (FirstExtension k n) := by
  apply IsGalois.of_card_aut_eq_finrank
  rw [firstExtension_aut_card k n c, firstExtension_finrank]

theorem firstTranslation_constants (c : SuzukiField n →+* k) (a b : SuzukiField n) :
    firstTranslation k n c a (firstConstants k n c b) = firstConstants k n c b :=
  firstTranslationHom_constants k n c a b

theorem firstTranslation_zero (c : SuzukiField n →+* k) : firstTranslation k n c 0 = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply firstR_algHom_ext
  change firstTranslation k n c 0 (firstR k n) = firstR k n
  rw [firstTranslation_R, map_zero, add_zero]

theorem firstTranslation_add (c : SuzukiField n →+* k) (a b : SuzukiField n) :
    firstTranslation k n c (a + b) = firstTranslation k n c a * firstTranslation k n c b := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply firstR_algHom_ext
  change firstTranslation k n c (a + b) (firstR k n) =
    firstTranslation k n c a (firstTranslation k n c b (firstR k n))
  simp only [firstTranslation_R, map_add, firstTranslation_constants, add_assoc]

noncomputable def firstTranslationGroupHom (c : SuzukiField n →+* k) :
    Multiplicative (SuzukiField n) →* (FirstExtension k n ≃ₐ[LaurentSeries k] FirstExtension k n) where
  toFun a := firstTranslation k n c a.toAdd
  map_one' := firstTranslation_zero k n c
  map_mul' a b := firstTranslation_add k n c a.toAdd b.toAdd

theorem firstTranslationGroupHom_bijective (c : SuzukiField n →+* k) :
    Function.Bijective (firstTranslationGroupHom k n c) := by
  have hinj : Function.Injective (firstTranslationGroupHom k n c) := by
    intro a b hab
    exact firstTranslation_injective k n c hab
  apply hinj.bijective_of_nat_card_le
  change Nat.card (FirstExtension k n ≃ₐ[LaurentSeries k] FirstExtension k n) ≤ Nat.card (SuzukiField n)
  rw [firstExtension_aut_card k n c, field_card]

/-- The Galois group is the additive group of Fq, acting by translation. -/
noncomputable def firstGaloisEquiv (c : SuzukiField n →+* k) :
    Multiplicative (SuzukiField n) ≃* (FirstExtension k n ≃ₐ[LaurentSeries k] FirstExtension k n) :=
  MulEquiv.ofBijective (firstTranslationGroupHom k n c) (firstTranslationGroupHom_bijective k n c)

theorem firstGaloisEquiv_apply_R (c : SuzukiField n →+* k) (a : Multiplicative (SuzukiField n)) :
    firstGaloisEquiv k n c a (firstR k n) = firstR k n + firstConstants k n c a.toAdd :=
  firstTranslation_R k n c a.toAdd

noncomputable def geometricFiniteEmbedding (n : ℕ) : SuzukiField n →+* GeometricConstants :=
  (IsAlgClosed.lift : SuzukiField n →ₐ[ZMod 2] GeometricConstants).toRingHom

instance geometricFirstExtension_isGalois (n : ℕ) :
    IsGalois GeometricLocalField (FirstExtension GeometricConstants n) :=
  firstExtension_isGalois GeometricConstants n (geometricFiniteEmbedding n)

end Suzuki
