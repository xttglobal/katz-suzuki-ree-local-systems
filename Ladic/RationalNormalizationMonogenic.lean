/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.MonogenicNormalizationModels

/-! The normalization of a polynomial target ring in a rational function
field is monogenic. All coordinate-chart finiteness and normalization
identifications are proved. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K A C : Type*} [Field K] [IsAlgClosed K] [CommRing A] [CommRing C]
  [Algebra K A] [Algebra A (RatFunc K)] [IsScalarTower K A (RatFunc K)]
  [Algebra A C] [Algebra C (RatFunc K)] [IsScalarTower A C (RatFunc K)]
  [IsIntegralClosure C A (RatFunc K)]
set_option backward.isDefEq.respectTransparency false

theorem rationalNormalization_monogenic (e : K[X] ≃ₐ[K] A)
    (hf : ¬ ∃ c, algebraMap A (RatFunc K) (e X) = RatFunc.C c) :
    ∃ x : C, Algebra.adjoin A ({x} : Set C) = ⊤ := by
  let f := algebraMap A (RatFunc K) (e X)
  obtain ⟨σ, hdeg⟩ := rational_exists_pole_coordinate f hf
  let g := σ f
  let D := rationalChartRing g.denom
  let u := rationalChartCoordinate g.num g.denom
  let m : D →+* RatFunc K := σ.symm.toRingHom.comp
    (rationalChartToFunctionField g.denom g.denom_ne_zero)
  have hd : IsDedekindDomain D := rationalChart_dedekind g.denom g.denom_ne_zero
  have hfrac : letI := m.toAlgebra; IsFractionRing D (RatFunc K) := by
    letI := rationalChartFunctionFieldAlgebra g.denom g.denom_ne_zero
    letI := rationalChart_fractionRing g.denom g.denom_ne_zero
    exact fractionRing_transport_field σ.symm.toRingEquiv
  have hpoly : m.comp (aeval u).toRingHom = (algebraMap A (RatFunc K)).comp e.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      change σ.symm (rationalChartToFunctionField g.denom g.denom_ne_zero
        (aeval u (Polynomial.C c))) = algebraMap A (RatFunc K) (e (Polynomial.C c))
      rw [aeval_C]
      change σ.symm (rationalChartToFunctionField g.denom g.denom_ne_zero
        (rationalChartPolynomialMap g.denom (Polynomial.C c))) = _
      rw [rationalChartToFunctionField_polynomial, RatFunc.algebraMap_C]
      rw [show e (Polynomial.C c) = algebraMap K A c from e.commutes c,
        ← IsScalarTower.algebraMap_apply K A (RatFunc K)]
      exact σ.symm.commutes c
    · change σ.symm (rationalChartToFunctionField g.denom g.denom_ne_zero (aeval u X)) = f
      rw [aeval_X, rationalChartToFunctionField_num_denom]
      exact σ.symm_apply_apply f
  letI : Algebra K[X] D := rationalChartTargetAlgebra g.num g.denom
  letI : Module K[X] D := Algebra.toModule
  letI : SMul K[X] D := Algebra.toSMul
  letI : Algebra A K[X] := e.symm.toRingHom.toAlgebra
  letI : Module A K[X] := Algebra.toModule
  letI : SMul A K[X] := Algebra.toSMul
  letI : Algebra A D := ((aeval u).toRingHom.comp e.symm.toRingHom).toAlgebra
  letI : Module A D := Algebra.toModule
  letI : SMul A D := Algebra.toSMul
  letI : IsScalarTower A K[X] D := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra D (RatFunc K) := m.toAlgebra
  letI : SMul D (RatFunc K) := Algebra.toSMul
  letI : SMul A (RatFunc K) := Algebra.toSMul
  letI : IsScalarTower A D (RatFunc K) := IsScalarTower.of_algebraMap_eq (fun a => by
    obtain ⟨p, rfl⟩ := e.surjective a
    change algebraMap A (RatFunc K) (e p) = m (aeval u (e.symm (e p)))
    rw [e.symm_apply_apply]
    exact (RingHom.congr_fun hpoly p).symm)
  letI : IsDedekindDomain D := hd
  letI : IsFractionRing D (RatFunc K) := hfrac
  letI : Module.Finite A K[X] :=
    Module.Finite.of_surjective (Algebra.linearMap A K[X]) e.symm.surjective
  letI : Module.Finite K[X] D := rationalChart_finite g.num g.denom g.isCoprime_num_denom hdeg
  letI : Module.Finite A D := Module.Finite.trans (R := A) K[X] D
  letI : IsIntegralClosure D A (RatFunc K) :=
    IsIntegralClosure.of_isIntegrallyClosed D A (RatFunc K)
  have hx : Algebra.adjoin A ({rationalChartPolynomialMap g.denom X} : Set D) = ⊤ :=
    adjoin_top_of_surjective_base e.symm.surjective _
      (rationalChart_adjoin_source g.num g.denom g.isCoprime_num_denom)
  let E : D ≃ₐ[A] C := IsIntegralClosure.equiv A D (RatFunc K) C
  refine ⟨E (rationalChartPolynomialMap g.denom X), ?_⟩
  change Algebra.adjoin A ({E.toAlgHom (rationalChartPolynomialMap g.denom X)} : Set C) = ⊤
  rw [← AlgHom.map_adjoin_singleton E.toAlgHom, hx, Algebra.map_top]
  exact (AlgHom.range_eq_top E.toAlgHom).mpr E.surjective

end Ladic
