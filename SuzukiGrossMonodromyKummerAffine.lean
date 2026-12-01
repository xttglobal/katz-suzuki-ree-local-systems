/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyKummerFourier
import SuzukiGrossMonodromyRadicial

/-! The map from the filled inverse Kummer line to the original Airy
line induces an isomorphism on geometric fundamental groups. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Polynomial
set_option autoImplicit false

variable (k : Type) [Field k] [CharP k 2]

/-- The inverse Kummer coordinate after the original normalization. -/
theorem affineKummerFrobeniusFactors (n : ℕ) (γ : kˣ) :
    let p : k[X] →+* k[X] := Polynomial.eval₂RingHom C (C (γ : k) * X ^ h n)
    let q : k[X] →+* k[X] := Polynomial.eval₂RingHom (C.comp (iterateFrobenius k 2 n))
      (C (↑γ⁻¹ : k) * X)
    p.comp q = iterateFrobenius k[X] 2 n ∧ q.comp p = iterateFrobenius k[X] 2 n := by
  dsimp only
  constructor
  · apply Polynomial.ringHom_ext
    · intro x
      simp [iterateFrobenius_def, h, Polynomial.eval₂_pow]
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval₂_X, map_mul, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul,
        iterateFrobenius_def, h]
  · apply Polynomial.ringHom_ext
    · intro x
      simp [iterateFrobenius_def, h, Polynomial.eval₂_pow]
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        map_mul, Polynomial.eval₂_C, iterateFrobenius_def, h]
      rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_pow, ← mul_assoc, ← map_pow, ← C_mul,
        ← mul_pow, Units.mul_inv, one_pow, C_1, one_mul]

theorem affineKummerFundamentalGroup_bijective (n : ℕ) (γ : kˣ)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of k[X])) (invariance : FrobeniusFactorEtaleInvariance) :
    Function.Bijective
      (finiteEtaleBaseChangeFundamentalGroupMap (affineKummerOriginalMap k n γ) x) := by
  obtain ⟨hcomp, hcomp'⟩ := affineKummerFrobeniusFactors k n γ
  exact invariance 2 n _ _ hcomp hcomp' x

def affineKummerFundamentalGroupEquiv (n : ℕ) (γ : kˣ) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of k[X])) (invariance : FrobeniusFactorEtaleInvariance) :
    FiniteEtaleFundamentalGroup x ≃*
      FiniteEtaleFundamentalGroup (x ≫ affineKummerOriginalMap k n γ) :=
  MulEquiv.ofBijective _ (affineKummerFundamentalGroup_bijective k n γ x invariance)

end Suzuki.GrossMonodromy
