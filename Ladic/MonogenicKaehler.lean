/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Isomorphisms

/-! The cotangent module of a one-generator, one-relation algebra is the
quotient by the derivative of its relation. This uses the conormal exact
sequence, and applies to the minimal-polynomial presentation of a
monogenic integral extension. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial TensorProduct
open scoped TensorProduct

section Presentation
variable (A B : Type*) [CommRing A] [CommRing B]
  [Algebra A B] [Algebra A[X] B] [IsScalarTower A A[X] B]

def polynomialCotangentBaseChangeEquiv :
    B ⊗[A[X]] Ω[A[X]⁄A] ≃ₗ[B] B :=
  (AlgebraTensorModule.congr (.refl B B) (KaehlerDifferential.polynomialEquiv A)).trans
    (AlgebraTensorModule.rid A[X] B B)

theorem polynomialCotangentBaseChangeEquiv_D (p : A[X]) :
    polynomialCotangentBaseChangeEquiv A B (1 ⊗ₜ KaehlerDifferential.D A A[X] p) =
      algebraMap A[X] B p.derivative := by
  simp only [polynomialCotangentBaseChangeEquiv, LinearEquiv.trans_apply,
    AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    KaehlerDifferential.polynomialEquiv_D, AlgebraTensorModule.rid_tmul,
    Algebra.smul_def, mul_one]

def monogenicCotangentMap : B →ₗ[B] Ω[B⁄A] :=
  (KaehlerDifferential.mapBaseChange A A[X] B).comp
    (polynomialCotangentBaseChangeEquiv A B).symm.toLinearMap

theorem monogenicCotangentMap_surjective
    (hs : Function.Surjective (algebraMap A[X] B)) :
    Function.Surjective (monogenicCotangentMap A B) :=
  (KaehlerDifferential.mapBaseChange_surjective A A[X] B hs).comp
    (polynomialCotangentBaseChangeEquiv A B).symm.surjective

theorem monogenicCotangentMap_ker (p : A[X])
    (hs : Function.Surjective (algebraMap A[X] B))
    (hk : RingHom.ker (algebraMap A[X] B) = Ideal.span {p}) :
    LinearMap.ker (monogenicCotangentMap A B) =
      Ideal.span {algebraMap A[X] B p.derivative} := by
  let e := polynomialCotangentBaseChangeEquiv A B
  have hp : algebraMap A[X] B p = 0 := by
    apply RingHom.mem_ker.mp
    rw [hk]
    exact Ideal.subset_span (Set.mem_singleton p)
  have hex := KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange A A[X] B hs
  apply le_antisymm
  · intro b hb
    have hz : KaehlerDifferential.mapBaseChange A A[X] B (e.symm b) = 0 := hb
    obtain ⟨z, hz⟩ := (hex (e.symm b)).mp hz
    obtain ⟨z, rfl⟩ := Ideal.toCotangent_surjective _ z
    have hzmem : z.1 ∈ Ideal.span {p} := hk ▸ z.2
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hzmem
    have hb' : algebraMap A[X] B (derivative z.1) = b := by
      have he := congrArg e hz
      simpa only [e, KaehlerDifferential.kerCotangentToTensor_toCotangent,
        polynomialCotangentBaseChangeEquiv_D, LinearEquiv.apply_symm_apply] using he
    rw [← hb', hq, derivative_mul, map_add, map_mul, map_mul, hp,
      zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · apply Ideal.span_le.mpr
    intro b hb
    obtain rfl := Set.mem_singleton_iff.mp hb
    have he : e.symm (algebraMap A[X] B p.derivative) =
        1 ⊗ₜ KaehlerDifferential.D A A[X] p := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply, polynomialCotangentBaseChangeEquiv_D]
    change KaehlerDifferential.mapBaseChange A A[X] B
      (e.symm (algebraMap A[X] B p.derivative)) = 0
    rw [he, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D,
      hp, map_zero, smul_zero]

def monogenicKaehlerEquivQuotient (p : A[X])
    (hs : Function.Surjective (algebraMap A[X] B))
    (hk : RingHom.ker (algebraMap A[X] B) = Ideal.span {p}) :
    Ω[B⁄A] ≃ₗ[B] B ⧸ Ideal.span {algebraMap A[X] B p.derivative} := by
  rw [← monogenicCotangentMap_ker A B p hs hk]
  exact ((monogenicCotangentMap A B).quotKerEquivOfSurjective
    (monogenicCotangentMap_surjective A B hs)).symm

theorem monogenicKaehler_annihilator (p : A[X])
    (hs : Function.Surjective (algebraMap A[X] B))
    (hk : RingHom.ker (algebraMap A[X] B) = Ideal.span {p}) :
    Module.annihilator B Ω[B⁄A] = Ideal.span {algebraMap A[X] B p.derivative} := by
  rw [(monogenicKaehlerEquivQuotient A B p hs hk).annihilator_eq,
    Ideal.annihilator_quotient]

end Presentation

section Integral
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [IsDomain A] [IsDomain B] [IsIntegrallyClosed A] [Module.IsTorsionFree A B]

def integralMonogenicKaehlerEquiv (x : B) (hi : IsIntegral A x)
    (hx : Algebra.adjoin A ({x} : Set B) = ⊤) :
    Ω[B⁄A] ≃ₗ[B] B ⧸ Ideal.span {aeval x (minpoly A x).derivative} := by
  letI : Algebra A[X] B := (aeval x).toRingHom.toAlgebra
  letI : IsScalarTower A A[X] B := IsScalarTower.of_algebraMap_eq
    (fun a => ((aeval x).commutes a).symm)
  have hs : Function.Surjective (algebraMap A[X] B) := by
    change Function.Surjective (aeval x)
    rwa [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at hx
  exact monogenicKaehlerEquivQuotient A B (minpoly A x) hs (minpoly.ker_eval hi)

theorem integralMonogenicKaehler_annihilator (x : B) (hi : IsIntegral A x)
    (hx : Algebra.adjoin A ({x} : Set B) = ⊤) :
    Module.annihilator B Ω[B⁄A] = Ideal.span {aeval x (minpoly A x).derivative} := by
  rw [(integralMonogenicKaehlerEquiv x hi hx).annihilator_eq,
    Ideal.annihilator_quotient]

end Integral
end Ladic
