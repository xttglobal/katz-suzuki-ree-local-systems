/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartAdicDomains
import «Adic spaces».CompletedResidueField
import Mathlib.Topology.Algebra.Valued.ValuedField

/-! Every point of the valuation spectrum has a canonical representative
in its completed valued residue field. Restriction along the evaluation
homomorphism recovers the original point, including its rank. -/
noncomputable section
namespace Katz.ValuedPoint
open ValuationSpectrum Valued
variable {A : Type} [CommRing A] (w : ValuationSpectrum A)
local notation "Q" => residueRing A w
local notation "K" => FractionRing Q
local notation "v" => residueFieldValuation A w
local notation "Γ" => valueGroup A w

abbrev field := (v).Completion

abbrev pointField : Field (field w) := inferInstance
abbrev pointGroup : LinearOrderedCommGroupWithZero (valueGroup A w) := inferInstance
abbrev pointValued : Valued (field w) (valueGroup A w) := inferInstance
abbrev pointComplete : CompleteSpace (field w) := inferInstance

def evaluation : A →+* field w :=
  (UniformSpace.Completion.coeRingHom.comp (WithVal.equiv v).symm.toRingHom).comp
    ((algebraMap Q K).comp (Ideal.Quotient.mk w.supp))

theorem evaluation_value (a : A) : (Valued.v : Valuation (field w) Γ) (evaluation w a) = canonicalValuation A w a := by
  change Valued.v (((WithVal.equiv v).symm (algebraMap Q K (Ideal.Quotient.mk w.supp a)) : WithVal v) : (v).Completion) = _
  rw [Valued.valuedCompletion_apply]
  change v (algebraMap Q K (Ideal.Quotient.mk w.supp a)) = _
  unfold residueFieldValuation
  rw [Valuation.extendToLocalization_apply_map_apply]
  rfl

theorem evaluation_represents : comap (evaluation w) (ofValuation (Valued.v : Valuation (field w) Γ)) = w := by
  letI := w.toValuativeRel
  apply ValuationSpectrum.ext
  funext a b
  change ((Valued.v : Valuation (field w) Γ) (evaluation w a) ≤ Valued.v (evaluation w b)) = w.vle a b
  simp only [evaluation_value]
  exact propext (ValuativeRel.valuation A).vle_iff_le.symm

/-- A presentation of a point in a complete valued field. The valuation
is allowed arbitrary rank, and evaluation must recover the original order. -/
structure Representative where
  E : Type
  Δ : Type
  [fieldE : Field E]
  [groupΔ : LinearOrderedCommGroupWithZero Δ]
  [valuedE : Valued E Δ]
  [completeE : CompleteSpace E]
  eval : A →+* E
  compare (a b : A) : (Valued.v : Valuation E Δ) (eval a) ≤ Valued.v (eval b) ↔ w.vle a b

attribute [instance] Representative.fieldE Representative.groupΔ Representative.valuedE Representative.completeE

def completedRepresentative : Representative w where
  E := field w
  Δ := valueGroup A w
  eval := evaluation w
  compare := fun a b => Iff.of_eq (congrArg (fun z : ValuationSpectrum A => z.vle a b) (evaluation_represents w))

end Katz.ValuedPoint
