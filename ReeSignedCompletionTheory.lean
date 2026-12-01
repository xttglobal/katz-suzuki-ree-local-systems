/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecialization
import Mathlib.RingTheory.LaurentSeries

/-! The standard completed algebraic closure theorem for a Laurent
series field with algebraically closed constant field. It includes
extension of isometric automorphisms and the induced residue field
identification. It applies to any chosen algebraic closure and any real
normalization equivalent to the Laurent valuation. -/

noncomputable section
namespace Katz
open Ladic
open scoped LaurentSeries WithZero
set_option autoImplicit false

structure LaurentAlgebraicCompletion {k A : Type} [Field k] [Field A]
    [Algebra (LaurentSeries k) A] (w : Valuation (LaurentSeries k) NNReal) where
  L : Type
  [field : Field L]
  [closed : IsAlgClosed L]
  v : Valuation L NNReal
  [complete : CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
  embed : A →+* L
  onBase (x : LaurentSeries k) : v (embed (algebraMap (LaurentSeries k) A x)) = w x
  residue : k ≃+* IsLocalRing.ResidueField v.valuationSubring
  residue_onConstants (x : k) :
    ∃ hx : embed (algebraMap (LaurentSeries k) A (algebraMap k (LaurentSeries k) x)) ∈ v.valuationSubring,
      IsLocalRing.residue v.valuationSubring
        ⟨embed (algebraMap (LaurentSeries k) A (algebraMap k (LaurentSeries k) x)), hx⟩ = residue x
  extendsAut (g : A ≃ₐ[LaurentSeries k] A) :
    ∃ σ : L ≃+* L, (∀ x, σ (embed x) = embed (g x)) ∧ (∀ x, v (σ x) = v x)

attribute [instance] LaurentAlgebraicCompletion.field LaurentAlgebraicCompletion.closed
  LaurentAlgebraicCompletion.complete

/-- Existence, uniqueness of the extended absolute value, and preservation
of residue for the standard completion. The residue on an algebraic
extension is algebraic, so it is unchanged over algebraically closed
constants. The dense embedding into the completion preserves the residue
because two integral elements at distance less than one have the same
residue. The action of every base automorphism extends by continuity. -/
structure LaurentCompletionTheory : Prop where
  completion (k A : Type) [Field k] [IsAlgClosed k] [Field A] [IsAlgClosed A]
    [Algebra (LaurentSeries k) A] [Algebra.IsAlgebraic (LaurentSeries k) A]
    (w : Valuation (LaurentSeries k) NNReal)
    (hw : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).IsEquiv w) :
    Nonempty (LaurentAlgebraicCompletion (A := A) w)
  unique (k L : Type) [Field k] [Field L]
    [Algebra (LaurentSeries k) L] [Algebra.IsAlgebraic (LaurentSeries k) L]
    (w : Valuation (LaurentSeries k) NNReal)
    (hw : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).IsEquiv w)
    (v₁ v₂ : Valuation L NNReal)
    (onBase₁ : ∀ x, v₁ (algebraMap (LaurentSeries k) L x) = w x)
    (onBase₂ : ∀ x, v₂ (algebraMap (LaurentSeries k) L x) = w x) :
    v₁ = v₂

end Katz
