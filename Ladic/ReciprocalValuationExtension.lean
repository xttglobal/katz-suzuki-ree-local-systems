/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PolynomialValuationExtension
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public noncomputable section

namespace Ladic

variable {k A B O R K : Type*}
  [CommRing k] [CommRing A] [CommRing B] [CommRing O]
  [Algebra k A] [Algebra k B] [Algebra A O] [Algebra B O]
  [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- A valuation point extends in one of two reciprocal polynomial charts.
The second branch retains the common-overlap map needed for gluing. -/
theorem reciprocalCharts_extension
    (eA : Polynomial k ≃ₐ[k] A) (eB : Polynomial k ≃ₐ[k] B)
    [IsLocalization.Away (eA Polynomial.X) O]
    (hC : (algebraMap A O).comp (algebraMap k A) =
      (algebraMap B O).comp (algebraMap k B))
    (hxy : algebraMap A O (eA Polynomial.X) * algebraMap B O (eB Polynomial.X) = 1)
    (α : A →+* K) (β : k →+* R)
    (hc : α.comp (algebraMap k A) = (algebraMap R K).comp β) :
    (∃ a : A →+* R, a.comp (algebraMap k A) = β ∧ (algebraMap R K).comp a = α) ∨
    (∃ (b : B →+* R) (γ : O →+* K), b.comp (algebraMap k B) = β ∧
      γ.comp (algebraMap A O) = α ∧ γ.comp (algebraMap B O) = (algebraMap R K).comp b) := by
  by_cases hz : α (eA Polynomial.X) = 0
  · obtain ⟨a, ha, hac⟩ := polynomialChart_extension eA α β hc 0 (by simp [hz])
    exact Or.inl ⟨a, hac, ha⟩
  rcases valuation_coordinate_or_inverse (R := R) (α (eA Polynomial.X)) with ⟨r, hr⟩ | ⟨r, hr⟩
  · obtain ⟨a, ha, hac⟩ := polynomialChart_extension eA α β hc r hr
    exact Or.inl ⟨a, hac, ha⟩
  · let γ : O →+* K := IsLocalization.Away.lift (eA Polynomial.X) (isUnit_iff_ne_zero.mpr hz)
    have hγ : γ.comp (algebraMap A O) = α := IsLocalization.Away.lift_comp _ _
    let δ : B →+* K := γ.comp (algebraMap B O)
    have hδc : δ.comp (algebraMap k B) = (algebraMap R K).comp β := by
      apply RingHom.ext
      intro c
      change γ (algebraMap B O (algebraMap k B c)) = algebraMap R K (β c)
      have hcc := RingHom.congr_fun hC c
      change algebraMap A O (algebraMap k A c) = algebraMap B O (algebraMap k B c) at hcc
      rw [← hcc]
      exact (RingHom.congr_fun hγ (algebraMap k A c)).trans (RingHom.congr_fun hc c)
    have hδx : δ (eB Polynomial.X) = (α (eA Polynomial.X))⁻¹ := by
      have hp := congrArg γ hxy
      rw [map_mul, map_one] at hp
      change γ (algebraMap A O (eA Polynomial.X)) * δ (eB Polynomial.X) = 1 at hp
      have hgx : γ (algebraMap A O (eA Polynomial.X)) = α (eA Polynomial.X) :=
        RingHom.congr_fun hγ (eA Polynomial.X)
      rw [hgx] at hp
      calc
        δ (eB Polynomial.X) = 1 * δ (eB Polynomial.X) := (one_mul _).symm
        _ = (α (eA Polynomial.X))⁻¹ * α (eA Polynomial.X) * δ (eB Polynomial.X) := by
          rw [inv_mul_cancel₀ hz]
        _ = (α (eA Polynomial.X))⁻¹ := by rw [mul_assoc, hp, mul_one]
    obtain ⟨b, hb, hbc⟩ := polynomialChart_extension eB δ β hδc r (hr.trans hδx.symm)
    exact Or.inr ⟨b, γ, hbc, hγ, hb.symm⟩

end Ladic
