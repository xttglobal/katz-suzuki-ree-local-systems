/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneSeriesSource
import Mathlib.RingTheory.PowerSeries.Substitution

/-! An isomorphism between the full quotient Laurent field and the Borel
quotient Laurent field at infinity. -/
noncomputable section
namespace Suzuki.GrossPlane
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {k : Type*} [Field k]

private def substitutionEquiv (P : PowerSeries k) (hP : P.constantCoeff = 0)
    (h₁ : IsUnit (P.coeff 1)) : PowerSeries k ≃ₐ[k] PowerSeries k := by
  let a := PowerSeries.HasSubst.of_constantCoeff_zero' hP
  let b := PowerSeries.HasSubst.substInvOfIsUnit P h₁
  apply AlgEquiv.ofAlgHom (PowerSeries.substAlgHom (R := k) a) (PowerSeries.substAlgHom (R := k) b)
  · ext1 f
    simp only [AlgHom.comp_apply,PowerSeries.coe_substAlgHom,AlgHom.id_apply]
    rw [PowerSeries.subst_comp_subst_apply b a,PowerSeries.subst_substInvOfIsUnit_left P hP h₁,
      PowerSeries.X_subst]
  · ext1 f
    simp only [AlgHom.comp_apply,PowerSeries.coe_substAlgHom,AlgHom.id_apply]
    rw [PowerSeries.subst_comp_subst_apply a b,PowerSeries.subst_substInvOfIsUnit_right P hP h₁,
      PowerSeries.X_subst]

def borelSeriesEquiv (n : ℕ) : PowerSeries k ≃ₐ[k] PowerSeries k :=
  substitutionEquiv (borelSeries n) (borelSeries_constant n) (by rw [borelSeries_leading]; exact isUnit_one)

theorem borelSeriesEquiv_X (n : ℕ) :
    borelSeriesEquiv n (PowerSeries.X : PowerSeries k) = borelSeries n :=
  PowerSeries.substAlgHom_X (PowerSeries.HasSubst.of_constantCoeff_zero' (borelSeries_constant n))

def borelLaurentEquiv (n : ℕ) : LaurentSeries k ≃ₐ[k] LaurentSeries k where
  __ := IsFractionRing.ringEquivOfRingEquiv (borelSeriesEquiv (k := k) n).toRingEquiv
  commutes' r := by
    change IsFractionRing.ringEquivOfRingEquiv (borelSeriesEquiv (k := k) n).toRingEquiv
      (algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.C r)) =
      algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.C r)
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    exact congrArg (algebraMap (PowerSeries k) (LaurentSeries k)) ((borelSeriesEquiv n).commutes r)

theorem borelLaurentEquiv_series (n : ℕ) (f : PowerSeries k) :
    borelLaurentEquiv n (seriesInclusion k f) = seriesInclusion k (borelSeriesEquiv n f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

theorem borelLaurentEquiv_parameter (n : ℕ) :
    borelLaurentEquiv n (localParameter k) = seriesInclusion k (borelSeries n) := by
  rw [localParameter,borelLaurentEquiv_series,borelSeriesEquiv_X]

theorem inverse_parameter_relation (n : ℕ) :
    localParameter k = (borelLaurentEquiv n).symm (localParameter k) *
      reverseNumerator n (localParameter k) ^ e n := by
  apply (borelLaurentEquiv n).injective
  rw [map_mul,AlgEquiv.apply_symm_apply,map_pow]
  simp only [reverseNumerator,map_add,map_pow,map_one,borelLaurentEquiv_parameter]
  exact (congrArg (seriesInclusion k) (borelSeries_equation (k := k) n)).trans (by
    simp [localParameter,reverseNumerator])

end Suzuki.GrossPlane
