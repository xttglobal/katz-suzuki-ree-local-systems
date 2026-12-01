/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.MonogenicKaehler

/-! For an algebra with a basis of its absolute cotangent module, the
relative cotangent module over a polynomial parameter is the quotient by
the derivative of that parameter. This is Jacobi–Zariski exactness. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial TensorProduct
open scoped TensorProduct

variable (K B : Type*) [CommRing K] [CommRing B]
  [Algebra K B] [Algebra K[X] B] [IsScalarTower K K[X] B]

theorem polynomialCotangentBaseChangeEquiv_symm (b : B) :
    (polynomialCotangentBaseChangeEquiv K B).symm b =
      b ⊗ₜ KaehlerDifferential.D K K[X] X := by
  apply (polynomialCotangentBaseChangeEquiv K B).injective
  simp [polynomialCotangentBaseChangeEquiv, AlgebraTensorModule.rid_tmul]

variable (e : Ω[B⁄K] ≃ₗ[B] B)

def polynomialParameterJacobian : B :=
  e (KaehlerDifferential.D K B (algebraMap K[X] B X))

def relativePolynomialCotangentMap : B →ₗ[B] Ω[B⁄K[X]] :=
  (KaehlerDifferential.map K K[X] B B).comp e.symm.toLinearMap

theorem relativePolynomialCotangentMap_surjective :
    Function.Surjective (relativePolynomialCotangentMap K B e) :=
  (KaehlerDifferential.map_surjective K K[X] B).comp e.symm.surjective

theorem relativePolynomialCotangentMap_ker :
    LinearMap.ker (relativePolynomialCotangentMap K B e) =
      Ideal.span {polynomialParameterJacobian K B e} := by
  let t := polynomialCotangentBaseChangeEquiv K B
  have ht (b : B) : KaehlerDifferential.mapBaseChange K K[X] B (t.symm b) =
      b • KaehlerDifferential.D K B (algebraMap K[X] B X) := by
    rw [polynomialCotangentBaseChangeEquiv_symm,
      KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]
  have hr := KaehlerDifferential.range_mapBaseChange K K[X] B
  apply le_antisymm
  · intro b hb
    have hb' : e.symm b ∈ LinearMap.range (KaehlerDifferential.mapBaseChange K K[X] B) := by
      rw [hr]
      exact hb
    obtain ⟨z, hz⟩ := hb'
    obtain ⟨c, rfl⟩ := t.symm.surjective z
    have he := congrArg e hz
    rw [ht, map_smul, LinearEquiv.apply_symm_apply] at he
    exact Submodule.mem_span_singleton.mpr ⟨c, he⟩
  · apply Ideal.span_le.mpr
    intro b hb
    obtain rfl := Set.mem_singleton_iff.mp hb
    change e.symm (e (KaehlerDifferential.D K B (algebraMap K[X] B X))) ∈
      LinearMap.ker (KaehlerDifferential.map K K[X] B B)
    rw [LinearEquiv.symm_apply_apply, ← hr]
    refine ⟨t.symm 1, ?_⟩
    rw [ht, one_smul]

def relativePolynomialKaehlerEquiv :
    Ω[B⁄K[X]] ≃ₗ[B] B ⧸ Ideal.span {polynomialParameterJacobian K B e} := by
  rw [← relativePolynomialCotangentMap_ker K B e]
  exact ((relativePolynomialCotangentMap K B e).quotKerEquivOfSurjective
    (relativePolynomialCotangentMap_surjective K B e)).symm

theorem relativePolynomialKaehler_annihilator :
    Module.annihilator B Ω[B⁄K[X]] =
      Ideal.span {polynomialParameterJacobian K B e} := by
  rw [(relativePolynomialKaehlerEquiv K B e).annihilator_eq,
    Ideal.annihilator_quotient]

end Ladic
