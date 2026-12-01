/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymRationalPoints
import Ladic.RationalChartOverlap
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! The fiber above infinity in a normalized cubic cover. The places,
ramification indices, residue degrees and fundamental equality are those
of the integral closure of the inverse-coordinate polynomial ring. -/
noncomputable section
namespace Ree.DefiningField
open Ladic Polynomial IsDedekindDomain Module RationalChartOverlap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (K : Type) [Field K]
abbrev infinityBaseIdeal : Ideal (inverseRing K) := Ideal.span {inverseCoordinate K}

private theorem inverseCoordinate_prime : Prime (inverseCoordinate K) :=
  (MulEquiv.prime_iff (p := (X : K[X])) (RationalInversion.polynomialEquiv K)).mpr Polynomial.prime_X

private theorem infinityBaseIdeal_ne : infinityBaseIdeal K ≠ ⊥ :=
  fun eq => inverseCoordinate_ne_zero K (Ideal.span_singleton_eq_bot.mp eq)

private instance : (infinityBaseIdeal K).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (inverseCoordinate_prime K).irreducible

def infinityBasePlace : HeightOneSpectrum (inverseRing K) :=
  ⟨infinityBaseIdeal K, inferInstance, infinityBaseIdeal_ne K⟩

theorem infinityBasePlace_abscissa :
    (infinityBasePlace K).valuation (RatFunc K) RatFunc.X = WithZero.exp 1 := by
  have e := (infinityBasePlace K).intValuation_singleton (inverseCoordinate_ne_zero K) rfl
  rw [← (infinityBasePlace K).valuation_of_algebraMap (K := RatFunc K)] at e
  change (infinityBasePlace K).valuation (RatFunc K) (inverseCoordinate K : RatFunc K) = _ at e
  rw [inverseCoordinate_coe, map_inv₀] at e
  simpa using congrArg Inv.inv e

variable {K} [CharP K 3]
variable (F : Type) [Field F] [Algebra (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
  [Algebra.IsSeparable (RatFunc K) F] [Algebra K F] [IsScalarTower K (RatFunc K) F]

local notation "R" => inverseRing K
local notation "Q" => RatFunc K
local instance (priority := 2500) : Algebra R F := ((algebraMap Q F).comp (algebraMap R Q)).toAlgebra
local instance (priority := 2500) : SMul R Q := Algebra.toSMul
local instance (priority := 2500) : SMul R F := Algebra.toSMul
local instance (priority := 2500) : Module R Q := Algebra.toModule
local instance (priority := 2500) : Module R F := Algebra.toModule
local instance : IsScalarTower R Q F := IsScalarTower.of_algebraMap_eq' rfl
local notation "S" => integralClosure R F
local instance (priority := 2500) : Algebra R S := inferInstanceAs (Algebra R (integralClosure R F))
local instance (priority := 2500) : SMul R S := Algebra.toSMul
local instance (priority := 2500) : Module R S := Algebra.toModule
local instance (priority := 2500) : Algebra S F := (integralClosure R F).toAlgebra
local instance (priority := 2500) : SMul S F := Algebra.toSMul
local instance (priority := 2500) : Module S F := Algebra.toModule
local instance : IsScalarTower R S F := IsScalarTower.of_algebraMap_eq' rfl
local instance : Module.IsTorsionFree R S := by
  apply Module.isTorsionFree_iff_algebraMap_injective.mpr
  intro a b h
  exact IsFractionRing.injective R Q ((algebraMap Q F).injective (congrArg Subtype.val h))
local instance : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R Q F S
local instance : Module.Finite R S := IsIntegralClosure.finite R Q F S
local instance : IsFractionRing S F := IsIntegralClosure.isFractionRing_of_finite_extension R Q F S

/-- The ramification and inertia degrees at infinity. The degree and
Artin–Schreier relation are sufficient over any field of characteristic
three, including every finite extension of the field of definition. -/
theorem normalized_cubic_fiber_at_infinity (f : K[X]) (d : 0 < f.natDegree)
    (prime : ¬3 ∣ f.natDegree) (degree : finrank Q F = 3)
    (y : F) (eqn : y^3-y = aeval (algebraMap Q F RatFunc.X) f) :
    ∃ P : Ideal S, P.IsPrime ∧ P.LiesOver (infinityBaseIdeal K) ∧
      (∀ J : Ideal S, J.IsPrime → J.LiesOver (infinityBaseIdeal K) → J = P) ∧
      (infinityBaseIdeal K).ramificationIdx' P = 3 ∧ (infinityBaseIdeal K).inertiaDeg' P = 1 := by
  classical
  let p := infinityBaseIdeal K
  let places := IsDedekindDomain.primesOverFinset p S
  let I := {J : Ideal S // J ∈ places}
  have infos (J : I) := (IsDedekindDomain.mem_primesOverFinset_iff (infinityBaseIdeal_ne K) _).mp J.property
  let e (J : I) := p.ramificationIdx' J.val
  let res (J : I) := p.inertiaDeg' J.val
  have epos (J : I) : 0 < e J := by
    letI := (infos J).1
    letI := (infos J).2
    exact Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver J.val (infinityBaseIdeal_ne K))
  have dpos (J : I) : 0 < res J := by
    letI := (infos J).1
    letI := (infos J).2
    exact Nat.pos_of_ne_zero (Ideal.inertiaDeg'_ne_zero p J.val)
  have ram (J : I) : 3 ∣ e J := by
    letI := (infos J).1
    letI := (infos J).2
    let w : HeightOneSpectrum S := ⟨J.val, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot (infinityBaseIdeal_ne K) J.val⟩
    let v := infinityBasePlace K
    haveI : (w.asIdeal).LiesOver v.asIdeal := (infos J).2
    have hx := HeightOneSpectrum.valuation_liesOver F v w (RatFunc.X : Q)
    rw [infinityBasePlace_abscissa] at hx
    have pole : w.valuation F (algebraMap Q F RatFunc.X) = WithZero.exp ((e J : ℕ) : ℤ) := by
      rw [← hx, ← WithZero.exp_nsmul]
      simp [e, v, w, p, infinityBasePlace]
    haveI : (w.valuation F).IsTrivialOn K := by
      constructor
      intro a ha
      rw [IsScalarTower.algebraMap_apply K Q F, ← HeightOneSpectrum.valuation_liesOver F v w]
      have hc : v.valuation Q (algebraMap K Q a) = 1 := by
        rw [IsScalarTower.algebraMap_apply K R Q, v.valuation_of_algebraMap]
        exact HeightOneSpectrum.intValuation_eq_one_iff.mpr
          (v.asIdeal.notMem_of_isUnit ((isUnit_iff_ne_zero.mpr ha).map (algebraMap K R)))
      rw [hc, one_pow]
    exact onePole_ramification f d prime _ y eqn (w.valuation F) (e J) (epos J) pole
  have sum : ∑ J : I, e J * res J = 3 := by
    rw [← degree, ← Ideal.sum_ramification_inertia S Q F (infinityBaseIdeal_ne K)]
    exact Finset.sum_attach places (fun P : Ideal S => p.ramificationIdx' P * p.inertiaDeg' P)
  obtain ⟨J,all,re,rf⟩ := onePole_unique_degreeOne e res epos dpos ram sum
  refine ⟨J.val, (infos J).1, (infos J).2, ?_, re, rf⟩
  intro H hprime hover
  exact congrArg Subtype.val (all ⟨H,
    (IsDedekindDomain.mem_primesOverFinset_iff (infinityBaseIdeal_ne K) _).mpr ⟨hprime,hover⟩⟩)

end Ree.DefiningField
