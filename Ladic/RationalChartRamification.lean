/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalChartFiberIdeal
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-! Mathlib's ramification index for a rational map is the root
multiplicity of its fiber polynomial. The algebra structure is the target
coordinate P/Q, rather than the source polynomial inclusion. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]

def rationalChartRamificationIndex (P Q : K[X]) (p : PrimeSpectrum (rationalChartRing Q)) : ℕ :=
  letI := rationalChartTargetAlgebra P Q
  p.asIdeal.ramificationIdx K[X]

theorem rationalChartPoint_ramificationIndex (P Q : K[X]) (c : K) (hc : Q.eval c ≠ 0)
    (hw : wronskian Q P ≠ 0) :
    rationalChartRamificationIndex P Q (rationalChartPoint Q c hc) =
      (rationalFiberPolynomial P Q c).rootMultiplicity c := by
  let p := rationalChartPoint Q c hc
  have hQ : Q ≠ 0 := fun hz => hc (by rw [hz, eval_zero])
  have hl : Module.length (rationalChartLocalRing Q p)
      (rationalChartLocalRing Q p ⧸ Ideal.span
        {rationalChartLocalPolynomialMap Q p (rationalFiberPolynomial P Q c)}) =
        ((rationalFiberPolynomial P Q c).rootMultiplicity c : ℕ∞) := by
    letI := Localization.Away.isDomain hQ
    letI : IsLocalization.AtPrime (rationalChartLocalRing Q p) (polynomialPointIdeal c) := by
      have hi : IsLocalization.AtPrime (rationalChartLocalRing Q p)
          (p.asIdeal.comap (rationalChartPolynomialMap Q).toRingHom) := by
        change IsLocalization.AtPrime (Localization.AtPrime p.asIdeal)
          (p.asIdeal.comap (algebraMap K[X] (Localization.Away Q)))
        infer_instance
      simpa only [p, rationalChartPoint_under] using hi
    exact polynomialLocal_quotient_length (rationalChartLocalRing Q p) c _
      (rationalFiberPolynomial_ne_zero P Q c hw)
  letI := rationalChartTargetAlgebra P Q
  letI : Module K[X] (rationalChartRing Q) := Algebra.toModule
  letI : SMul K[X] (rationalChartRing Q) := Algebra.toSMul
  unfold rationalChartRamificationIndex
  rw [Ideal.ramificationIdx_def]
  change (Module.length (rationalChartLocalRing Q p)
    (rationalChartLocalRing Q p ⧸ (p.asIdeal.comap
      (aeval (R := K) (rationalChartCoordinate P Q)).toRingHom).map
        ((algebraMap (rationalChartRing Q) (rationalChartLocalRing Q p)).comp
          (aeval (R := K) (rationalChartCoordinate P Q)).toRingHom))).toNat = _
  rw [show p.asIdeal.comap (aeval (R := K) (rationalChartCoordinate P Q)).toRingHom =
      polynomialPointIdeal (P.eval c / Q.eval c) from rationalChartPoint_target P Q c hc,
    rationalChart_local_fiber_ideal, hl, ENat.toNat_coe]

theorem rationalChartPoint_ramificationIndex_pos (P Q : K[X]) (c : K) (hc : Q.eval c ≠ 0)
    (hw : wronskian Q P ≠ 0) :
    0 < rationalChartRamificationIndex P Q (rationalChartPoint Q c hc) := by
  rw [rationalChartPoint_ramificationIndex P Q c hc hw]
  exact (rootMultiplicity_pos (rationalFiberPolynomial_ne_zero P Q c hw)).mpr
    (rationalFiberPolynomial_eval P Q c hc)

theorem rationalChartPointKaehler_tame_length (P Q : K[X]) (c : K) (hc : Q.eval c ≠ 0)
    (hw : wronskian Q P ≠ 0)
    (he : (rationalChartRamificationIndex P Q (rationalChartPoint Q c hc) : K) ≠ 0) :
    Module.length (rationalChartLocalRing Q (rationalChartPoint Q c hc))
      (rationalChartLocalDifferentials P Q (rationalChartPoint Q c hc)) =
        ((rationalChartRamificationIndex P Q (rationalChartPoint Q c hc) - 1 : ℕ) : ℕ∞) := by
  rw [rationalChartPoint_ramificationIndex P Q c hc hw] at he ⊢
  rw [rationalChartPointKaehler_length P Q c hc hw, rationalFiberPolynomial_tame_order P Q c hc hw he]

end Ladic
