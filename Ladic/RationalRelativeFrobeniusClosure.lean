/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalRelativeFrobenius
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Extend the relative rational Frobenius to an automorphism of an
algebraic closure. The algebraic-closure comparison extends the
coefficient twist; the closure's Frobenius is an automorphism. This
supplies geometric-point transport, not a hypothesized group map. -/

@[expose] public noncomputable section
namespace Ladic
open scoped Polynomial
variable (k : Type*) [Field k] (p r : ℕ) [ExpChar k p] [PerfectRing k p]
  (Ω : Type*) [Field Ω] [Algebra (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]
  [ExpChar Ω p] [PerfectRing Ω p]

def rationalInverseCoefficientClosureEquiv : Ω ≃+* Ω :=
  IsAlgClosure.equivOfEquiv Ω Ω (rationalCoefficientFrobeniusEquiv k p r).symm

theorem rationalInverseCoefficientClosureEquiv_restrict (x : RatFunc k) :
    rationalInverseCoefficientClosureEquiv k p r Ω (algebraMap (RatFunc k) Ω x) =
      algebraMap (RatFunc k) Ω ((rationalCoefficientFrobeniusEquiv k p r).symm x) :=
  IsAlgClosure.equivOfEquiv_algebraMap Ω Ω _ x

def rationalRelativeFrobeniusClosureEquiv : Ω ≃+* Ω :=
  (rationalInverseCoefficientClosureEquiv k p r Ω).trans (iterateFrobeniusEquiv Ω p r)

theorem rationalRelativeFrobeniusClosureEquiv_restrict (x : RatFunc k) :
    rationalRelativeFrobeniusClosureEquiv k p r Ω (algebraMap (RatFunc k) Ω x) =
      algebraMap (RatFunc k) Ω (rationalRelativeFrobenius k p r x) := by
  change iterateFrobeniusEquiv Ω p r
      (rationalInverseCoefficientClosureEquiv k p r Ω (algebraMap (RatFunc k) Ω x)) = _
  rw [rationalInverseCoefficientClosureEquiv_restrict, iterateFrobeniusEquiv_def,
    ← map_pow]
  rfl

theorem rationalRelativeFrobeniusClosureEquiv_surjective :
    Function.Surjective (rationalRelativeFrobeniusClosureEquiv k p r Ω) :=
  (rationalRelativeFrobeniusClosureEquiv k p r Ω).surjective

theorem rationalRelativeFrobenius_fixing_iff (σ : Ω ≃+* Ω) :
    (∀ x : RatFunc k, σ (algebraMap (RatFunc k) Ω
      (rationalRelativeFrobenius k p r x)) =
        algebraMap (RatFunc k) Ω (rationalRelativeFrobenius k p r x)) ↔
    (∀ x : RatFunc k, σ (algebraMap (RatFunc k) Ω x) =
      algebraMap (RatFunc k) Ω x) := by
  constructor
  · intro h x
    obtain ⟨a, ha⟩ := rationalRelativeFrobenius_power_mem_range k p r x
    apply (iterateFrobeniusEquiv Ω p r).injective
    simp only [iterateFrobeniusEquiv_def]
    rw [← map_pow σ, ← map_pow (algebraMap (RatFunc k) Ω), ← ha]
    exact h a
  · intro h x
    exact h (rationalRelativeFrobenius k p r x)

def rationalRelativeFrobeniusGaloisConjugate (σ : Ω ≃ₐ[RatFunc k] Ω) :
    Ω ≃ₐ[RatFunc k] Ω where
  toRingEquiv :=
    ((rationalRelativeFrobeniusClosureEquiv k p r Ω).symm.trans σ.toRingEquiv).trans
      (rationalRelativeFrobeniusClosureEquiv k p r Ω)
  commutes' := by
    apply (rationalRelativeFrobenius_fixing_iff k p r Ω _).mp
    intro x
    change rationalRelativeFrobeniusClosureEquiv k p r Ω
      (σ ((rationalRelativeFrobeniusClosureEquiv k p r Ω).symm
        (algebraMap (RatFunc k) Ω (rationalRelativeFrobenius k p r x)))) = _
    rw [← rationalRelativeFrobeniusClosureEquiv_restrict,
      RingEquiv.symm_apply_apply, AlgEquiv.commutes,
      rationalRelativeFrobeniusClosureEquiv_restrict]

def rationalRelativeFrobeniusGaloisConjugateInverse (σ : Ω ≃ₐ[RatFunc k] Ω) :
    Ω ≃ₐ[RatFunc k] Ω where
  toRingEquiv :=
    ((rationalRelativeFrobeniusClosureEquiv k p r Ω).trans σ.toRingEquiv).trans
      (rationalRelativeFrobeniusClosureEquiv k p r Ω).symm
  commutes' x := by
    change (rationalRelativeFrobeniusClosureEquiv k p r Ω).symm
      (σ (rationalRelativeFrobeniusClosureEquiv k p r Ω
        (algebraMap (RatFunc k) Ω x))) = _
    rw [rationalRelativeFrobeniusClosureEquiv_restrict, AlgEquiv.commutes,
      ← rationalRelativeFrobeniusClosureEquiv_restrict, RingEquiv.symm_apply_apply]

def rationalRelativeFrobeniusGaloisEquiv :
    (Ω ≃ₐ[RatFunc k] Ω) ≃* (Ω ≃ₐ[RatFunc k] Ω) where
  toFun := rationalRelativeFrobeniusGaloisConjugate k p r Ω
  invFun := rationalRelativeFrobeniusGaloisConjugateInverse k p r Ω
  left_inv σ := by
    apply AlgEquiv.ext
    intro x
    change (rationalRelativeFrobeniusClosureEquiv k p r Ω).symm
      (rationalRelativeFrobeniusClosureEquiv k p r Ω
        (σ ((rationalRelativeFrobeniusClosureEquiv k p r Ω).symm
          (rationalRelativeFrobeniusClosureEquiv k p r Ω x)))) = σ x
    rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  right_inv σ := by
    apply AlgEquiv.ext
    intro x
    change rationalRelativeFrobeniusClosureEquiv k p r Ω
      ((rationalRelativeFrobeniusClosureEquiv k p r Ω).symm
        (σ (rationalRelativeFrobeniusClosureEquiv k p r Ω
          ((rationalRelativeFrobeniusClosureEquiv k p r Ω).symm x)))) = σ x
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  map_mul' σ τ := by
    apply AlgEquiv.ext
    intro x
    change rationalRelativeFrobeniusClosureEquiv k p r Ω
      ((σ * τ) ((rationalRelativeFrobeniusClosureEquiv k p r Ω).symm x)) =
        rationalRelativeFrobeniusClosureEquiv k p r Ω
          (σ ((rationalRelativeFrobeniusClosureEquiv k p r Ω).symm
            (rationalRelativeFrobeniusClosureEquiv k p r Ω
              (τ ((rationalRelativeFrobeniusClosureEquiv k p r Ω).symm x)))))
    rw [AlgEquiv.mul_apply, RingEquiv.symm_apply_apply]

end Ladic
