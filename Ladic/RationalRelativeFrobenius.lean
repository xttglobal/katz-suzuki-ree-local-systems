/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Relative Frobenius on a rational function field over perfect constants.
The inverse coefficient twist is explicit: absolute Frobenius by itself
does not fix the geometric constant field. This module does not identify
the normalized Gm map or prove any torsor base-change comparison. -/

@[expose] public noncomputable section
namespace Ladic
open scoped Polynomial
variable (k : Type*) [Field k] (p r : ℕ) [ExpChar k p] [PerfectRing k p]

def rationalCoefficientFrobeniusEquiv : RatFunc k ≃+* RatFunc k :=
  IsFractionRing.ringEquivOfRingEquiv
    (Polynomial.mapEquiv (iterateFrobeniusEquiv k p r))

theorem rationalCoefficientFrobeniusEquiv_constants (c : k) :
    rationalCoefficientFrobeniusEquiv k p r (algebraMap k (RatFunc k) c) =
      algebraMap k (RatFunc k) (iterateFrobeniusEquiv k p r c) := by
  have hc (a : k) : algebraMap k (RatFunc k) a =
      algebraMap k[X] (RatFunc k) (Polynomial.C a) := by
    rw [RatFunc.algebraMap_apply]
    simp only [Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply, map_one, div_one]
  rw [hc c, hc (iterateFrobeniusEquiv k p r c), rationalCoefficientFrobeniusEquiv,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change algebraMap k[X] (RatFunc k)
      ((Polynomial.C c).map (iterateFrobeniusEquiv k p r).toRingHom) = _
  rw [Polynomial.map_C]
  rfl

theorem rationalCoefficientFrobeniusEquiv_variable :
    rationalCoefficientFrobeniusEquiv k p r
      (algebraMap k[X] (RatFunc k) Polynomial.X) =
        algebraMap k[X] (RatFunc k) Polynomial.X := by
  simp [rationalCoefficientFrobeniusEquiv,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]

def rationalRelativeFrobenius : RatFunc k →ₐ[k] RatFunc k where
  toRingHom := (iterateFrobenius (RatFunc k) p r).comp
    (rationalCoefficientFrobeniusEquiv k p r).symm.toRingHom
  commutes' c := by
    have hs : (rationalCoefficientFrobeniusEquiv k p r).symm
        (algebraMap k (RatFunc k) c) =
        algebraMap k (RatFunc k) ((iterateFrobeniusEquiv k p r).symm c) := by
      apply (rationalCoefficientFrobeniusEquiv k p r).injective
      rw [RingEquiv.apply_symm_apply, rationalCoefficientFrobeniusEquiv_constants,
        RingEquiv.apply_symm_apply]
    change iterateFrobenius (RatFunc k) p r
      ((rationalCoefficientFrobeniusEquiv k p r).symm
        (algebraMap k (RatFunc k) c)) = _
    rw [hs, iterateFrobenius_def, ← map_pow,
      ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]

theorem rationalRelativeFrobenius_variable :
    rationalRelativeFrobenius k p r (algebraMap k[X] (RatFunc k) Polynomial.X) =
      (algebraMap k[X] (RatFunc k) Polynomial.X) ^ (p ^ r) := by
  change iterateFrobenius (RatFunc k) p r
    ((rationalCoefficientFrobeniusEquiv k p r).symm
      (algebraMap k[X] (RatFunc k) Polynomial.X)) = _
  rw [show (rationalCoefficientFrobeniusEquiv k p r).symm
      (algebraMap k[X] (RatFunc k) Polynomial.X) =
      algebraMap k[X] (RatFunc k) Polynomial.X from
    (rationalCoefficientFrobeniusEquiv k p r).symm_apply_eq.mpr
      (rationalCoefficientFrobeniusEquiv_variable k p r).symm]
  rfl

theorem rationalRelativeFrobenius_power_mem_range (x : RatFunc k) :
    x ^ (p ^ r) ∈ (rationalRelativeFrobenius k p r).toRingHom.range := by
  refine ⟨rationalCoefficientFrobeniusEquiv k p r x, ?_⟩
  change iterateFrobenius (RatFunc k) p r
    ((rationalCoefficientFrobeniusEquiv k p r).symm
      (rationalCoefficientFrobeniusEquiv k p r x)) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

theorem rationalRelativeFrobenius_isPurelyInseparable :
    letI : Algebra (RatFunc k) (RatFunc k) :=
      (rationalRelativeFrobenius k p r).toRingHom.toAlgebra
    IsPurelyInseparable (RatFunc k) (RatFunc k) := by
  letI : Algebra (RatFunc k) (RatFunc k) :=
    (rationalRelativeFrobenius k p r).toRingHom.toAlgebra
  apply (isPurelyInseparable_iff_pow_mem (RatFunc k) p).mpr
  intro x
  exact ⟨r, rationalRelativeFrobenius_power_mem_range k p r x⟩

end Ladic
