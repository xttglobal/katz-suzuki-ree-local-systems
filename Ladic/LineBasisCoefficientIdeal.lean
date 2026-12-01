/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Length

/-! The coefficient ideal of a section of a free rank-one module is the
intrinsic annihilator of its quotient module. Hence both its ideal and its
quotient length are independent of the chosen linear basis. -/
@[expose] public noncomputable section
namespace Ladic

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def lineSectionQuotientCoordinate (e : M ≃ₗ[R] R) (ω : M) :
    (M ⧸ Submodule.span R {ω}) ≃ₗ[R] (R ⧸ Ideal.span {e ω}) :=
  Submodule.Quotient.equiv (Submodule.span R {ω}) (Ideal.span {e ω}) e (by
    rw [Submodule.map_span, Set.image_singleton]
    rfl)

theorem lineSectionQuotient_annihilator (e : M ≃ₗ[R] R) (ω : M) :
    Module.annihilator R (M ⧸ Submodule.span R {ω}) = Ideal.span {e ω} := by
  rw [(lineSectionQuotientCoordinate e ω).annihilator_eq, Ideal.annihilator_quotient]

theorem lineSectionCoefficientIdeal_basis_independent (e f : M ≃ₗ[R] R) (ω : M) :
    Ideal.span {e ω} = Ideal.span {f ω} :=
  (lineSectionQuotient_annihilator e ω).symm.trans (lineSectionQuotient_annihilator f ω)

theorem lineSectionQuotient_length (e : M ≃ₗ[R] R) (ω : M) :
    Module.length R (M ⧸ Submodule.span R {ω}) =
      Module.length R (R ⧸ Ideal.span {e ω}) :=
  (lineSectionQuotientCoordinate e ω).length_eq

end Ladic
