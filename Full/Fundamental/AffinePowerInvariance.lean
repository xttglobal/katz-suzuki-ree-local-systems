/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePowerCoverGroups
import SuzukiGrossMonodromyRadicial

/-!
# The affine relative Frobenius from the Suzuki-side Frobenius factor invariance

`Katz.AffinePowerFundamentalInvariance` (the map `X ↦ X ^ (p ^ d)` on `k[X]` induces a bijection
on geometric fundamental groups) is the instance `A = B = k[X]` of
`Suzuki.GrossMonodromy.FrobeniusFactorEtaleInvariance`: the reverse ring map is the coefficient
Frobenius `Polynomial.map (iterateFrobenius k p d)`, and both composites are the absolute
Frobenius power of `k[X]` (checked on constants and on `X`, as in the library's
`laurentFrobeniusFactors`).
-/

noncomputable section
namespace Katz.FullFundamental
open CategoryTheory AlgebraicGeometry Ladic Polynomial
set_option autoImplicit false

section
variable {k : Type} [Field k] (p d : ℕ) [Fact p.Prime] [CharP k p]

/-- The power map `X ↦ X ^ (p ^ d)` on `k[X]`, as in `Katz.AffinePowerFundamentalInvariance`. -/
abbrev affinePowerRingHom : k[X] →+* k[X] :=
  Polynomial.eval₂RingHom (Polynomial.C : k →+* k[X]) (X ^ (p ^ d))

/-- The coefficient Frobenius on `k[X]`. -/
abbrev affineCoefficientFrobenius : k[X] →+* k[X] :=
  Polynomial.mapRingHom (iterateFrobenius k p d)

theorem affinePower_comp_coefficientFrobenius :
    (affinePowerRingHom p d).comp (affineCoefficientFrobenius (k := k) p d) =
      iterateFrobenius k[X] p d := by
  apply Polynomial.ringHom_ext
  · intro a
    change eval₂ C (X ^ (p ^ d)) ((C a).map (iterateFrobenius k p d)) = iterateFrobenius k[X] p d (C a)
    rw [Polynomial.map_C, eval₂_C, iterateFrobenius_def, iterateFrobenius_def, C_pow]
  · simp [iterateFrobenius_def]

theorem coefficientFrobenius_comp_affinePower :
    (affineCoefficientFrobenius (k := k) p d).comp (affinePowerRingHom p d) =
      iterateFrobenius k[X] p d := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, coe_eval₂RingHom, coe_mapRingHom, Polynomial.map_C, eval₂_C, iterateFrobenius_def, C_pow]
  · simp [iterateFrobenius_def]

end

/-- `Katz.AffinePowerFundamentalInvariance` follows from
`Suzuki.GrossMonodromy.FrobeniusFactorEtaleInvariance`. -/
theorem affinePowerFundamentalInvariance_of_frobeniusFactor
    (invariance : Suzuki.GrossMonodromy.FrobeniusFactorEtaleInvariance) :
    AffinePowerFundamentalInvariance := by
  intro k Ω _ _ _ p d _ _ x
  exact invariance p d (affinePowerRingHom p d) (affineCoefficientFrobenius p d)
    (affinePower_comp_coefficientFrobenius p d) (coefficientFrobenius_comp_affinePower p d) x

end Katz.FullFundamental

#print axioms Katz.FullFundamental.affinePowerFundamentalInvariance_of_frobeniusFactor
