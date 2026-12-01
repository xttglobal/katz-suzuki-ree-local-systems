/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalInversionDegree
public import Ladic.RationalInversion
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Every nonconstant rational function over an algebraically closed field
has a source coordinate in which infinity is a pole. The coordinate change
is an automorphism of the rational function field. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]
set_option backward.isDefEq.respectTransparency false

def rationalTranslation (c : K) : RatFunc K ≃ₐ[K] RatFunc K :=
  IsFractionRing.algEquivOfAlgEquiv (Polynomial.algEquivAevalXAddC c)

theorem rationalTranslation_polynomial (c : K) (P : K[X]) :
    rationalTranslation c (algebraMap K[X] (RatFunc K) P) =
      algebraMap K[X] (RatFunc K) (P.comp (X + C c)) := by
  simp [rationalTranslation, Polynomial.algEquivAevalXAddC_apply, comp_eq_aeval]

def rationalPoleCoordinate (c : K) : RatFunc K ≃ₐ[K] RatFunc K :=
  (rationalTranslation c).trans (RationalInversion.coordinateInversion K)

theorem rationalPoleCoordinate_intDegree (f : RatFunc K) (hf : f ≠ 0) (c : K) :
    (rationalPoleCoordinate c f).intDegree =
      (f.denom.rootMultiplicity c : ℤ) - (f.num.rootMultiplicity c : ℤ) := by
  have hp : f.num.comp (X + C c) ≠ 0 := by
    intro h
    apply RatFunc.num_ne_zero hf
    apply (Polynomial.algEquivAevalXAddC c).injective
    simpa [Polynomial.algEquivAevalXAddC_apply, ← comp_eq_aeval] using h
  have hq : f.denom.comp (X + C c) ≠ 0 := by
    intro h
    apply f.denom_ne_zero
    apply (Polynomial.algEquivAevalXAddC c).injective
    simpa [Polynomial.algEquivAevalXAddC_apply, ← comp_eq_aeval] using h
  conv_lhs => rw [← RatFunc.num_div_denom f]
  simp only [rationalPoleCoordinate, AlgEquiv.trans_apply, map_div₀,
    rationalTranslation_polynomial]
  change (((RationalInversion.coordinateInversion K).toAlgHom
      (algebraMap K[X] (RatFunc K) (f.num.comp (X + C c)))) /
    ((RationalInversion.coordinateInversion K).toAlgHom
      (algebraMap K[X] (RatFunc K) (f.denom.comp (X + C c))))).intDegree = _
  rw [RatFunc.intDegree_div
      ((_root_.map_ne_zero (RationalInversion.coordinateInversion K).toAlgHom).mpr (RatFunc.algebraMap_ne_zero hp))
      ((_root_.map_ne_zero (RationalInversion.coordinateInversion K).toAlgHom).mpr (RatFunc.algebraMap_ne_zero hq)),
    rationalInversion_polynomial_intDegree (RationalInversion.coordinateInversion K).toAlgHom
      (RationalInversion.coordinateInversion_X K) _ hp,
    rationalInversion_polynomial_intDegree (RationalInversion.coordinateInversion K).toAlgHom
      (RationalInversion.coordinateInversion_X K) _ hq,
    ← rootMultiplicity_eq_rootMultiplicity, ← rootMultiplicity_eq_rootMultiplicity]
  ring

theorem rational_exists_pole_coordinate [IsAlgClosed K] (f : RatFunc K)
    (hf : ¬ ∃ c, f = RatFunc.C c) :
    ∃ σ : RatFunc K ≃ₐ[K] RatFunc K, (σ f).denom.natDegree < (σ f).num.natDegree := by
  by_cases hd : f.denom.natDegree < f.num.natDegree
  · exact ⟨AlgEquiv.refl, hd⟩
  have hden : f.denom.natDegree ≠ 0 := by
    intro h
    apply hf
    apply (RatFunc.eq_C_iff f).mpr
    exact ⟨by omega, h⟩
  have hdeg : f.denom.degree ≠ 0 := by
    intro h
    apply hden
    exact natDegree_eq_of_degree_eq_some h
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root f.denom hdeg
  have hpc : f.num.eval c ≠ 0 := by
    obtain ⟨a, b, hab⟩ := f.isCoprime_num_denom
    intro h
    have he := congrArg (eval c) hab
    simp [hc.eq_zero, h] at he
  have hz : f.num.rootMultiplicity c = 0 := rootMultiplicity_eq_zero hpc
  have hpos : 0 < f.denom.rootMultiplicity c := (rootMultiplicity_pos f.denom_ne_zero).mpr hc
  have hfn : f ≠ 0 := by intro h; apply hf; exact ⟨0, by simp [h]⟩
  refine ⟨rationalPoleCoordinate c, ?_⟩
  have he := rationalPoleCoordinate_intDegree f hfn c
  rw [hz, Nat.cast_zero, sub_zero] at he
  rw [RatFunc.intDegree] at he
  omega

end Ladic
