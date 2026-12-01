/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.RatFunc.Basic

/-! The canonical Laurent coordinate ring has the rational function field
as its fraction field. All maps retain T as the rational variable, so
relative Frobenius can be compared on coordinate rings. -/

@[expose] public noncomputable section
namespace Ladic
open scoped Polynomial
variable (k : Type*) [Field k]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def rationalVariableUnit : (RatFunc k)ˣ :=
  Units.mk0 (algebraMap k[X] (RatFunc k) Polynomial.X)
    (by
      intro h
      have he : algebraMap k[X] (RatFunc k) Polynomial.X =
          algebraMap k[X] (RatFunc k) 0 := by
        simpa only [map_zero] using h
      exact Polynomial.X_ne_zero ((RatFunc.algebraMap_injective (K := k)) he))

def laurentRationalEmbedding : LaurentPolynomial k →ₐ[k] RatFunc k where
  toRingHom := LaurentPolynomial.eval₂ (algebraMap k (RatFunc k)) (rationalVariableUnit k)
  commutes' c := by simp [LaurentPolynomial.algebraMap_apply]

theorem laurentRationalEmbedding_polynomial :
    (laurentRationalEmbedding k).toRingHom.comp
      (algebraMap k[X] (LaurentPolynomial k)) = algebraMap k[X] (RatFunc k) := by
  apply Polynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C]
    change LaurentPolynomial.eval₂ (algebraMap k (RatFunc k)) (rationalVariableUnit k)
      (LaurentPolynomial.C c) = _
    rw [LaurentPolynomial.eval₂_C]
    rw [RatFunc.algebraMap_apply]
    simp only [Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply, map_one, div_one]
  · rw [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
    change LaurentPolynomial.eval₂ (algebraMap k (RatFunc k)) (rationalVariableUnit k)
      (LaurentPolynomial.T (1 : ℕ)) = _
    rw [LaurentPolynomial.eval₂_T_n, pow_one]
    rfl

theorem laurentRationalEmbedding_variable (m : ℕ) :
    laurentRationalEmbedding k (LaurentPolynomial.T m) =
      (algebraMap k[X] (RatFunc k) Polynomial.X) ^ m := by
  simp [laurentRationalEmbedding, LaurentPolynomial.eval₂_T_n, rationalVariableUnit]

theorem laurentRationalEmbedding_intertwines (φ : RatFunc k →ₐ[k] RatFunc k)
    (ψ : LaurentPolynomial k →ₐ[k] LaurentPolynomial k) (m : ℕ)
    (hφ : φ (algebraMap k[X] (RatFunc k) Polynomial.X) =
      (algebraMap k[X] (RatFunc k) Polynomial.X) ^ m)
    (hψ : ψ (LaurentPolynomial.T 1) = LaurentPolynomial.T m) :
    φ.toRingHom.comp (laurentRationalEmbedding k).toRingHom =
      (laurentRationalEmbedding k).toRingHom.comp ψ.toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : k[X]))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C]
    change φ (laurentRationalEmbedding k (LaurentPolynomial.C c)) =
      laurentRationalEmbedding k (ψ (LaurentPolynomial.C c))
    change φ (laurentRationalEmbedding k (algebraMap k (LaurentPolynomial k) c)) =
      laurentRationalEmbedding k (ψ (algebraMap k (LaurentPolynomial k) c))
    simp only [AlgHom.commutes]
  · simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_X]
    change φ (laurentRationalEmbedding k (LaurentPolynomial.T 1)) =
      laurentRationalEmbedding k (ψ (LaurentPolynomial.T 1))
    rw [hψ, laurentRationalEmbedding_variable k m]
    have h1 := laurentRationalEmbedding_variable k 1
    simp only [Nat.cast_one, pow_one] at h1
    rw [h1]
    exact hφ

theorem laurentRationalEmbedding_injective : Function.Injective (laurentRationalEmbedding k) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (Polynomial.X : k[X])) (laurentRationalEmbedding k).toRingHom).mpr
  intro a b
  have ha := RingHom.congr_fun (laurentRationalEmbedding_polynomial k) a
  have hb := RingHom.congr_fun (laurentRationalEmbedding_polynomial k) b
  simp only [RingHom.comp_apply] at ha hb
  rw [ha, hb, LaurentPolynomial.algebraMap_eq_toLaurent,
    LaurentPolynomial.algebraMap_eq_toLaurent]
  constructor
  · intro h
    exact congrArg (algebraMap k[X] (RatFunc k)) ((Polynomial.toLaurent_inj a b).mp h)
  · intro h
    exact congrArg Polynomial.toLaurent ((RatFunc.algebraMap_injective (K := k)) h)

theorem laurentRationalEmbedding_isFractionRing :
    letI : Algebra (LaurentPolynomial k) (RatFunc k) :=
      (laurentRationalEmbedding k).toRingHom.toAlgebra
    IsFractionRing (LaurentPolynomial k) (RatFunc k) := by
  letI : Algebra (LaurentPolynomial k) (RatFunc k) :=
    (laurentRationalEmbedding k).toRingHom.toAlgebra
  letI : FaithfulSMul (LaurentPolynomial k) (RatFunc k) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (laurentRationalEmbedding_injective k)
  apply IsFractionRing.of_field
  intro x
  induction x using RatFunc.induction_on with
  | _ a b hb =>
    refine ⟨Polynomial.toLaurent a, Polynomial.toLaurent b, ?_⟩
    have ha := RingHom.congr_fun (laurentRationalEmbedding_polynomial k) a
    have hb' := RingHom.congr_fun (laurentRationalEmbedding_polynomial k) b
    change _ = (laurentRationalEmbedding k).toRingHom (Polynomial.toLaurent a) /
      (laurentRationalEmbedding k).toRingHom (Polynomial.toLaurent b)
    simpa only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent] using
      congrArg₂ (fun u v : RatFunc k => u / v) ha.symm hb'.symm

end Ladic
