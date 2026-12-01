/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.AdditiveFieldBasics
import Suzuki.TraceDuality

/-! Degree of the additive extension from nontriviality of all nonzero
Artin–Schreier characters. The argument uses the constructed splitting
field and the nondegenerate finite-field trace pairing.
-/

namespace Suzuki

open Polynomial IntermediateField

variable (K : Type*) [Field K] [CharP K 2] (n : ℕ) (b : K) (c : SuzukiField n →+* K)

omit [CharP K 2] in
theorem additiveSplitting_automorphism_constants
    (σ : AdditiveSplittingField K n b ≃ₐ[K] AdditiveSplittingField K n b) (r : SuzukiField n) :
    σ (additiveSplittingConstants K n b c r) = additiveSplittingConstants K n b c r := σ.commutes (c r)

noncomputable def additiveGaloisImage : Submodule (ZMod 2) (SuzukiField n) where
  carrier := {r | ∃ σ : AdditiveSplittingField K n b ≃ₐ[K] AdditiveSplittingField K n b,
    σ (additiveSplittingRoot K n b) = additiveSplittingRoot K n b + additiveSplittingConstants K n b c r}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro r t ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨σ * τ, ?_⟩
    rw [AlgEquiv.mul_apply, hτ, map_add, hσ, additiveSplitting_automorphism_constants, map_add, add_assoc]
  smul_mem' := by
    intro a r hr
    have ha : a = (0 : ZMod 2) ∨ a = 1 := by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ha with rfl | rfl
    · simp only [zero_smul]
      exact ⟨1, by simp⟩
    · simpa only [one_smul] using hr

theorem additiveGaloisImage_eq_top
    (hAS : ∀ z : SuzukiField n, z ≠ 0 → ¬ ∃ y : K, y ^ 2 + y = c z * b) :
    additiveGaloisImage K n b c = ⊤ := by
  by_contra hproper
  obtain ⟨z, hz, hann⟩ := trace_annihilator_exists n (additiveGaloisImage K n b c) hproper
  let x := V n (additiveSplittingConstants K n b c z * additiveSplittingRoot K n b)
  have hfixed (σ : AdditiveSplittingField K n b ≃ₐ[K] AdditiveSplittingField K n b) : σ x = x := by
    obtain ⟨r, hr⟩ := additiveSplitting_automorphism_difference K n b c σ
    have hrS : r ∈ additiveGaloisImage K n b c := ⟨σ, hr⟩
    have htrace := hann r hrS
    have hv : σ x = V n (additiveSplittingConstants K n b c z *
        (additiveSplittingRoot K n b + additiveSplittingConstants K n b c r)) := by
      change σ.toRingHom (V n _) = _
      rw [map_V, map_mul]
      rw [show σ.toRingHom (additiveSplittingConstants K n b c z) =
        additiveSplittingConstants K n b c z from σ.commutes (c z)]
      rw [show σ.toRingHom (additiveSplittingRoot K n b) =
        additiveSplittingRoot K n b + additiveSplittingConstants K n b c r from hr]
    rw [hv, mul_add, V_add, ← map_mul, ← map_V (additiveSplittingConstants K n b c), htrace, map_zero, add_zero]
  obtain ⟨y, hy⟩ := (IsGalois.mem_range_algebraMap_iff_fixed x).mpr hfixed
  apply hAS z hz
  refine ⟨y, ?_⟩
  apply (algebraMap K (AdditiveSplittingField K n b)).injective
  rw [map_add, map_pow, hy, map_mul]
  change x ^ 2 + x = additiveSplittingConstants K n b c z * algebraMap K (AdditiveSplittingField K n b) b
  dsimp only [x]
  rw [V_sq_add, mul_pow]
  have hzq : additiveSplittingConstants K n b c z ^ q n = additiveSplittingConstants K n b c z := by
    rw [← map_pow, field_pow_q]
  rw [hzq, ← mul_add, additiveSplittingRoot_equation]

include c in
theorem additiveSplitting_finrank_le : Module.finrank K (AdditiveSplittingField K n b) ≤ q n := by
  have hZ : aeval (additiveSplittingRoot K n b) (additiveTowerPolynomial n b) = 0 := by
    rw [additiveTowerPolynomial_aeval, additiveSplittingRoot_equation, CharTwo.add_self_eq_zero]
  have hd := IntermediateField.adjoin.finrank
    (Algebra.IsIntegral.isIntegral (R := K) (additiveSplittingRoot K n b))
  rw [additiveSplittingRoot_adjoin K n b c, IntermediateField.finrank_top'] at hd
  rw [hd, ← additiveTowerPolynomial_natDegree n b]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ hZ) (additiveTowerPolynomial_monic n b).ne_zero

theorem additiveSplitting_finrank
    (hAS : ∀ z : SuzukiField n, z ≠ 0 → ¬ ∃ y : K, y ^ 2 + y = c z * b) :
    Module.finrank K (AdditiveSplittingField K n b) = q n := by
  apply le_antisymm (additiveSplitting_finrank_le K n b c)
  have hex (r : SuzukiField n) : ∃ σ : AdditiveSplittingField K n b ≃ₐ[K] AdditiveSplittingField K n b,
      σ (additiveSplittingRoot K n b) = additiveSplittingRoot K n b + additiveSplittingConstants K n b c r := by
    have hr : r ∈ additiveGaloisImage K n b c := by rw [additiveGaloisImage_eq_top K n b c hAS]; trivial
    exact hr
  let f (r : SuzukiField n) := (hex r).choose
  have hf : Function.Injective f := by
    intro r t hrt
    have hh := congrArg (fun σ : AdditiveSplittingField K n b ≃ₐ[K] AdditiveSplittingField K n b =>
      σ (additiveSplittingRoot K n b)) hrt
    rw [(hex r).choose_spec, (hex t).choose_spec] at hh
    exact (additiveSplittingConstants K n b c).injective (add_left_cancel hh)
  have hc := Nat.card_le_card_of_injective f hf
  rw [field_card, IsGalois.card_aut_eq_finrank] at hc
  exact hc

end Suzuki
