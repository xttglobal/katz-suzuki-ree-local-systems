/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.RingTheory.DedekindDomain.Basic

@[expose] public noncomputable section

/-! The polynomial chart in the inverse rational coordinate, as a
subalgebra of the same rational function field. Its fraction field is the
original field, so no competing polynomial algebra structure is installed. -/

namespace Ladic.RationalInversion

variable (k : Type*) [Field k]

theorem inverse_transcendental : Transcendental k (RatFunc.X⁻¹ : RatFunc k) :=
  fun h => RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)

theorem inverse_adjoin_top :
    IntermediateField.adjoin k ({RatFunc.X⁻¹} : Set (RatFunc k)) = ⊤ := by
  apply top_unique
  rw [← RatFunc.adjoin_X]
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  have hx' : x = RatFunc.X := Set.mem_singleton_iff.mp hx
  subst x
  simpa using (IntermediateField.adjoin k ({RatFunc.X⁻¹} : Set (RatFunc k))).inv_mem
    (IntermediateField.subset_adjoin k _ (Set.mem_singleton _))

def polynomialRing : Subalgebra k (RatFunc k) :=
  Algebra.adjoin k {RatFunc.X⁻¹}

def polynomialEquiv : Polynomial k ≃ₐ[k] polynomialRing k :=
  Polynomial.algEquivOfTranscendental k _ (inverse_transcendental k)

theorem polynomialEquiv_X :
    (polynomialEquiv k Polynomial.X : RatFunc k) = RatFunc.X⁻¹ := by
  exact congrArg (fun x : Algebra.adjoin k ({RatFunc.X⁻¹} : Set (RatFunc k)) =>
    (x : RatFunc k))
      (Polynomial.algEquivOfTranscendental_apply_X k _ (inverse_transcendental k))

instance polynomialRing_principal : IsPrincipalIdealRing (polynomialRing k) :=
  IsPrincipalIdealRing.of_surjective (polynomialEquiv k).toRingHom (polynomialEquiv k).surjective

instance polynomialRing_fractionRing : IsFractionRing (polynomialRing k) (RatFunc k) := by
  apply IsFractionRing.of_field
  intro z
  have hz : z ∈ IntermediateField.adjoin k ({RatFunc.X⁻¹} : Set (RatFunc k)) := by
    rw [inverse_adjoin_top]
    trivial
  obtain ⟨x, hx, y, hy, hxy⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩

def coordinateInversion : RatFunc k ≃ₐ[k] RatFunc k :=
  (RatFunc.algEquivOfTranscendental _ (inverse_transcendental k)).trans
    ((IntermediateField.equivOfEq (inverse_adjoin_top k)).trans IntermediateField.topEquiv)

theorem coordinateInversion_X : coordinateInversion k RatFunc.X = RatFunc.X⁻¹ := by
  simp [coordinateInversion]

end Ladic.RationalInversion
