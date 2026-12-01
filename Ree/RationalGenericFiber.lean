/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalLocalFinite
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section

/-! Localizing the local normalization along the nonzero base elements
recovers the rational equation field. This is the algebraic generic fiber,
with both structural embeddings retained. -/

namespace Ree.RationalEquationField

open scoped nonZeroDivisors TensorProduct

instance genericFiber_localization (n : ℕ) :
    IsLocalization
      (Algebra.algebraMapSubmonoid (valuationRing n) (baseValuationRing n)⁰)
      (embeddedField n) :=
  IsIntegralClosure.isLocalization (baseValuationRing n) (Base n)
    (embeddedField n) (valuationRing n)

instance genericFiber_pushout (n : ℕ) :
    Algebra.IsPushout (baseValuationRing n) (valuationRing n) (Base n) (embeddedField n) :=
  Algebra.isPushout_of_isLocalization (baseValuationRing n)⁰ (Base n)
    (valuationRing n) (embeddedField n)

noncomputable def genericFiberEquiv (n : ℕ) :
    valuationRing n ⊗[baseValuationRing n] Base n ≃ₐ[valuationRing n] embeddedField n :=
  Algebra.IsPushout.equiv (baseValuationRing n) (valuationRing n) (Base n) (embeddedField n)

theorem genericFiberEquiv_tmul (n : ℕ) (a : valuationRing n) (b : Base n) :
    genericFiberEquiv n (a ⊗ₜ[baseValuationRing n] b) =
      (a : embeddedField n) * algebraMap (Base n) (embeddedField n) b :=
  Algebra.IsPushout.equiv_tmul _ _ _ _ a b

end Ree.RationalEquationField
