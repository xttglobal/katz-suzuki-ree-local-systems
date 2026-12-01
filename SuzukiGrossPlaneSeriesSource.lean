/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneWildDiskSource
import Suzuki.AdicHensel
import Mathlib.RingTheory.AdicCompletion.Completeness

/-! Reversion of the quotient at infinity. Its Borel parameter is
a power series in the reciprocal of the full quotient coordinate.
The resulting Laurent element is fixed by every local deck transformation. -/
noncomputable section
namespace Suzuki.GrossPlane
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (n : ℕ) {k : Type*} [Field k]

theorem exists_borelSeries (w : PowerSeries k) (hw : PowerSeries.constantCoeff w = 0) :
    ∃ s : PowerSeries k, s = w * reverseNumerator n s ^ e n ∧
      PowerSeries.constantCoeff s = 0 := by
  let I : Ideal (PowerSeries k) := Ideal.span {PowerSeries.X}
  have hwI : w ∈ I := Ideal.mem_span_singleton.mpr (PowerSeries.X_dvd_iff.mpr hw)
  let Q : (PowerSeries k)[X] := (reverseNumerator n X) ^ e n
  let P : (PowerSeries k)[X] := X - C w * Q
  have hp : P.eval 0 ∈ I := by
    simpa [P] using I.neg_mem (I.mul_mem_right (Q.eval 0) hwI)
  have hd : IsUnit (Ideal.Quotient.mk I (P.derivative.eval 0)) := by
    simp [P,Polynomial.derivative_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hwI]
  obtain ⟨s,hs,hsI⟩ := adic_hensel I P 0 hp hd
  refine ⟨s,?_,?_⟩
  · exact sub_eq_zero.mp (by simpa [P,Q,Polynomial.IsRoot,reverseNumerator] using hs)
  · apply PowerSeries.X_dvd_iff.mp
    exact Ideal.mem_span_singleton.mp (show s ∈ I by simpa using hsI)

/-- The Borel parameter in the completed full quotient field. -/
def borelSeries : PowerSeries k :=
  (exists_borelSeries n (PowerSeries.X : PowerSeries k) PowerSeries.constantCoeff_X).choose

theorem borelSeries_equation :
    borelSeries (k := k) n = PowerSeries.X * reverseNumerator n (borelSeries n) ^ e n :=
  (exists_borelSeries n (PowerSeries.X : PowerSeries k) PowerSeries.constantCoeff_X).choose_spec.1

theorem borelSeries_constant : PowerSeries.constantCoeff (borelSeries (k := k) n) = 0 :=
  (exists_borelSeries n (PowerSeries.X : PowerSeries k) PowerSeries.constantCoeff_X).choose_spec.2

theorem borelSeries_leading : PowerSeries.coeff 1 (borelSeries (k := k) n) = 1 := by
  conv_lhs => rw [borelSeries_equation]
  rw [PowerSeries.coeff_succ_X_mul 0,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [reverseNumerator,borelSeries_constant]

end Suzuki.GrossPlane
