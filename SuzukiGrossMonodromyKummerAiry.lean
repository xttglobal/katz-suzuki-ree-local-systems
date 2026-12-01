/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiDescendedFibre
import Ladic.LaurentKummerPowerCover

/-! The original Airy phase and the descended phase agree globally over
the Laurent coordinate ring after Kummer pullback. This is an equality
of the Witt polynomials before taking cohomology. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open Polynomial Ladic

variable {k R : Type} [Field k] [CharP k 2] [CommRing R] [CharP R 2]
  (c : k →+* R) (a : Rˣ)

abbrev phasePullback (x : R) : k[X][X] →+* R[X] :=
  Polynomial.mapRingHom (Polynomial.eval₂RingHom c x)

/-- Rescale the integration variable over the coefficient base. -/
def scaleIntegration : R[X] ≃ₐ[R] R[X] :=
  algEquivOfCompEqX (C (a : R) * X) (C (↑a⁻¹ : R) * X)
    (by simp [← C_mul, ← mul_assoc]) (by simp [← C_mul, ← mul_assoc])

private theorem scaleIntegration_X :
    scaleIntegration a X = C (a : R) * X := by simp [scaleIntegration]

/-- The universal Kummer comparison. Taking `a` to be the Laurent variable
gives the original Airy sheaf on the Kummer line. Taking `a` to be its
(h)-th power also includes the radicial pullback. -/
theorem kummerAiry_globalPhase (n : ℕ) :
    W₂.map (scaleIntegration a).toRingHom
      (W₂.map (phasePullback c ((↑a⁻¹ : R) ^ e n)) (DescendedFibre.family (k := k) n)) =
    W₂.map (phasePullback c (a : R)) (actualAiryFamilyPhase (K := k) n) := by
  have hmul : (↑a⁻¹ : R) ^ e n * (a : R) ^ e n = 1 := by
    rw [← mul_pow, Units.inv_mul, one_pow]
  have hC (x : R) : (scaleIntegration a).toRingHom (C x) = C x := by
    change scaleIntegration a (algebraMap R R[X] x) = algebraMap R R[X] x
    exact (scaleIntegration a).commutes x
  have hX : (scaleIntegration a).toRingHom X = C (a : R) * X := scaleIntegration_X a
  simp only [DescendedFibre.family, actualAiryFamilyPhase, phasePullback, map_add, map_Q,
    map_mul, map_pow, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_X,
    W₂.map_pair, map_zero, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, hC, hX, mul_pow]
  simp only [← mul_assoc, ← map_pow C, ← map_mul C, hmul, map_one, one_mul]

/-- The coefficient substitution in the comparison is the inverse Kummer
power on the Laurent base. -/
theorem inverseKummer_power_parameter (n : ℕ) :
    (phasePullback (LaurentPolynomial.C : k →+* LaurentPolynomial k)
      ((↑((laurentPowerVariableUnit k)⁻¹) : LaurentPolynomial k) ^ e n)
      : k[X][X] →+* (LaurentPolynomial k)[X]) =
    Polynomial.mapRingHom ((LaurentPolynomial.invert (R := k)).toRingHom.comp
      ((laurentPowerRingHom k (e n)).comp Polynomial.toLaurent)) := by
  have h : Polynomial.eval₂RingHom (LaurentPolynomial.C : k →+* LaurentPolynomial k)
      ((↑((laurentPowerVariableUnit k)⁻¹) : LaurentPolynomial k) ^ e n) =
      (LaurentPolynomial.invert (R := k)).toRingHom.comp
        ((laurentPowerRingHom k (e n)).comp Polynomial.toLaurent) := by
    apply Polynomial.ringHom_ext
    · intro x
      simp [laurentPowerRingHom]
    · simp [laurentPowerRingHom_variable, laurentPowerVariableUnit]
  exact congrArg Polynomial.mapRingHom h

section NormalizedKummer
variable (k) [IsAlgClosed k]

/-- The Kummer equation after the relative power and the Gross
normalization. Its inverse parameter for the original Airy family is a
constant multiple of the inverse relative Frobenius. -/
theorem kummerAiry_normalizedParameter (n : ℕ) (κ : kˣ) :
    ∃ γ : kˣ,
      ((Units.map (LaurentPolynomial.C : k →+* LaurentPolynomial k).toMonoidHom γ *
        (laurentPowerVariableUnit k)⁻¹ ^ h n)⁻¹) ^ e n =
      (Units.map (LaurentPolynomial.C : k →+* LaurentPolynomial k).toMonoidHom κ⁻¹ *
        (laurentPowerVariableUnit k) ^ e n) ^ h n := by
  obtain ⟨g, hg⟩ := IsAlgClosed.exists_pow_nat_eq ((κ : k) ^ h n) (e_pos n)
  have hg₀ : g ≠ 0 := by
    intro hz
    rw [hz, zero_pow (e_pos n).ne'] at hg
    exact (pow_ne_zero _ κ.ne_zero) hg.symm
  let γ := Units.mk0 g hg₀
  have hγ : γ ^ e n = κ ^ h n := Units.ext hg
  let mapC := Units.map (LaurentPolynomial.C : k →+* LaurentPolynomial k).toMonoidHom
  let t := laurentPowerVariableUnit k
  refine ⟨γ, ?_⟩
  change ((mapC γ * t⁻¹ ^ h n)⁻¹) ^ e n = (mapC κ⁻¹ * t ^ e n) ^ h n
  rw [inv_pow, mul_pow, ← map_pow, hγ, map_pow, ← pow_mul, Nat.mul_comm (h n), pow_mul]
  simp [mul_pow, mul_comm, inv_pow]

/-- On the normalized Kummer cover, rescale the integration coordinate
and obtain the pullback of the original Airy phase by the affine
relative Frobenius in the inverse Kummer coordinate. -/
theorem kummerAiry_normalizedGlobalPhase (n : ℕ) (κ : kˣ) :
    ∃ γ : kˣ,
      let c := LaurentPolynomial.C (R := k)
      let b := laurentPowerVariableUnit k
      let a := Units.map c.toMonoidHom γ * b⁻¹ ^ h n
      let z := (Units.map c.toMonoidHom κ⁻¹ * b ^ e n) ^ h n
      W₂.map (scaleIntegration a).toRingHom
        (W₂.map (phasePullback c (z : LaurentPolynomial k)) (DescendedFibre.family (k := k) n)) =
      W₂.map (phasePullback c (a : LaurentPolynomial k)) (actualAiryFamilyPhase (K := k) n) := by
  obtain ⟨γ, hγ⟩ := kummerAiry_normalizedParameter k n κ
  refine ⟨γ, ?_⟩
  let c := LaurentPolynomial.C (R := k)
  let b := laurentPowerVariableUnit k
  let a := Units.map c.toMonoidHom γ * b⁻¹ ^ h n
  let z := (Units.map c.toMonoidHom κ⁻¹ * b ^ e n) ^ h n
  have hu : a⁻¹ ^ e n = z := hγ
  have hz : (↑a⁻¹ : LaurentPolynomial k) ^ e n = (z : LaurentPolynomial k) := by
    rw [← Units.val_pow_eq_pow_val, hu]
  change W₂.map (scaleIntegration a).toRingHom
      (W₂.map (phasePullback c (z : LaurentPolynomial k)) (DescendedFibre.family (k := k) n)) = _
  rw [← hz]
  have hc : Function.LeftInverse (LaurentPolynomial.eval₂ (RingHom.id k) (1 : kˣ)) c := by
    intro x
    simp [c]
  letI : CharP (LaurentPolynomial k) 2 := charP_of_injective_ringHom hc.injective 2
  exact kummerAiry_globalPhase c a n

end NormalizedKummer

end Suzuki.GrossMonodromy
