/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossValuedClosure
import SuzukiCompletedRigiditySource
import ReeSignedCompletionTheory
import Full.Fundamental.LaurentValuationCore

/-!
# The fields `laurentHenselian` and `unique` of `CompleteValuationTheory`

* `laurentHenselian` is proved outright, verbatim:
  `completeValuationTheory_laurentHenselian`.
* `unique` is stated for an arbitrary `w` with Henselian valuation ring. Mathlib has no
  "Henselian ⇒ unique extension" theorem; it has uniqueness over *complete* fields
  (`spectralNorm_unique_field_norm_ext`). Every use of `unique` in the library has
  `K ≃+* k((X))` and `w` equivalent to the Laurent valuation (the Henselian instance at each use
  site is itself produced by `laurentHenselian` from exactly that data). We prove the field in that
  form outright: `completeValuationTheory_uniqueLaurent`, which takes the same `(k, e, hw)` as
  `laurentHenselian` in place of `[HenselianLocalRing w.valuationSubring]`.
* `CompleteValuationTheoryReduced` keeps the other fields, `closure` and `finiteHenselian`. The
  four library declarations that open the structure are reproved below with the same conclusions:
  `grossGeometricClosure`, `closure_henselian_subfield` (from the reduced structure) and
  `closure_extends_chart` (no input) of `SuzukiGrossValuedClosure.lean`, and
  `closureAlgebraicCore_lift` of `SuzukiCompletedRigiditySource.lean` (from `extend` only). The
  uses of the other two fields are proved in `Full/Mathlib/` without the structure.
* The Ree-side `Katz.LaurentCompletionTheory.unique` field is also proved outright:
  `laurentCompletionTheory_unique`.
-/

noncomputable section
namespace Katz.FullFundamental
open Ladic Suzuki.GrossMonodromy
open scoped WithZero
set_option autoImplicit false

/-- **Field `laurentHenselian`**, exactly as stated in `CompleteValuationTheory`. -/
theorem completeValuationTheory_laurentHenselian (k K : Type) [Field k] [Field K]
    (e : K ≃+* LaurentSeries k) (w : Valuation K NNReal)
    (hw : w.IsEquiv (Valued.v.comap e.toRingHom)) :
    HenselianLocalRing w.valuationSubring :=
  laurent_valuationSubring_henselian e w hw

/-- **Field `unique`, restated for Laurent-type `K`** (the hypothesis
`[HenselianLocalRing w.valuationSubring]` is replaced by the data `e, hw` from which every use
site builds that instance). -/
theorem completeValuationTheory_uniqueLaurent (k K L : Type) [Field k] [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] (e : K ≃+* LaurentSeries k) (w : Valuation K NNReal)
    (hw : w.IsEquiv (Valued.v.comap e.toRingHom)) (v₁ v₂ : Valuation L NNReal)
    (h₁ : ∀ x, v₁ (algebraMap K L x) = w x) (h₂ : ∀ x, v₂ (algebraMap K L x) = w x) :
    v₁ = v₂ :=
  laurent_valuation_extension_unique e w hw v₁ v₂ h₁ h₂

/-- The complete-field form of `unique` (for any `w` whose real absolute value is complete). -/
theorem completeValuationTheory_uniqueComplete (K L : Type) [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] (w : Valuation K NNReal) [w.IsNontrivial]
    [CompleteSpace (WithAbs (valuationRealAbsoluteValue w))] (v₁ v₂ : Valuation L NNReal)
    (h₁ : ∀ x, v₁ (algebraMap K L x) = w x) (h₂ : ∀ x, v₂ (algebraMap K L x) = w x) :
    v₁ = v₂ := by
  refine valuation_extension_unique_of_complete w (valuationRealAbsoluteValue w) (fun _ => rfl)
    ?_ v₁ v₂ h₁ h₂
  obtain ⟨x, hx0, hx1⟩ := ‹w.IsNontrivial›.exists_val_nontrivial
  rcases lt_or_gt_of_ne hx1 with h | h
  · refine ⟨x⁻¹, ?_⟩
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨pos_iff_ne_zero.mpr hx0, h⟩
  · exact ⟨x, h⟩

/-- The `unique` field of the Ree-side `Katz.LaurentCompletionTheory`, proved
outright. -/
theorem laurentCompletionTheory_unique (k L : Type) [Field k] [Field L]
    [Algebra (LaurentSeries k) L] [Algebra.IsAlgebraic (LaurentSeries k) L]
    (w : Valuation (LaurentSeries k) NNReal)
    (hw : (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).IsEquiv w)
    (v₁ v₂ : Valuation L NNReal)
    (onBase₁ : ∀ x, v₁ (algebraMap (LaurentSeries k) L x) = w x)
    (onBase₂ : ∀ x, v₂ (algebraMap (LaurentSeries k) L x) = w x) :
    v₁ = v₂ :=
  laurent_valuation_extension_unique (RingEquiv.refl _) w (fun x y => (hw x y).symm)
    v₁ v₂ onBase₁ onBase₂

/-- `CompleteValuationTheory` without the two fields proved here. -/
structure CompleteValuationTheoryReduced : Prop where
  closure (K : Type) [Field K] (w : Valuation K NNReal) [w.IsNontrivial] :
    Nonempty (GeometricValuedClosure w)
  finiteHenselian (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (w : Valuation K NNReal) [HenselianLocalRing w.valuationSubring]
    (v : Valuation L NNReal) (h : ∀ x, v (algebraMap K L x) = w x) :
    HenselianLocalRing v.valuationSubring

/-- The reduced structure is implied by the full one, so taking it in place of
`CompleteValuationTheory` weakens the assumptions. -/
theorem CompleteValuationTheoryReduced.of_full (std : CompleteValuationTheory) :
    CompleteValuationTheoryReduced :=
  ⟨std.closure, std.finiteHenselian⟩

end Katz.FullFundamental

namespace Suzuki.GrossMonodromy
open Katz.FullFundamental Ladic

local notation "kbar" => GeometricConstants
local notation "F" => LaurentSeries kbar
local notation "MB" => InertiaPoint.Base
local notation "M" => SecondExtension kbar

/-- `grossGeometricClosure`, from the reduced structure. -/
def grossGeometricClosureReduced (n : ℕ) (std : CompleteValuationTheoryReduced) :
    GeometricValuedClosure (grossBaseValue n) := by
  letI := grossBaseValue_nontrivial n
  exact (std.closure F (grossBaseValue n)).some

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))

/-- `closure_extends_chart` (SuzukiGrossValuedClosure.lean), with no valuation-theory input at
all: the only field it used was `unique` (with the Henselian instance from `laurentHenselian`). -/
theorem closure_extends_chart_reduced (κ : kbarˣ)
    (a : letI := scaledChartBaseAlgebra n κ C.Ω
      M n →ₐ[MB n] C.Ω) : ∀ x, C.value (a x) = originalSuzukiSecondRealValuation n x := by
  letI := scaledChartBaseAlgebra n κ C.Ω
  have hequiv : (markedBaseValue n).IsEquiv
      (Valued.v.comap (chartBaseInGross n κ).toRingEquiv.toRingHom) := by
    intro x y
    exact (markedBaseValue_equiv n x y).trans (by
      change _ ↔ Valued.v (chartBaseInGross n κ x) ≤ Valued.v (chartBaseInGross n κ y)
      rw [scaledBase_discrete, scaledBase_discrete])
  have he := completeValuationTheory_uniqueLaurent kbar (MB n) (M n)
    (chartBaseInGross n κ).toRingEquiv (markedBaseValue n) hequiv
    (C.value.comap a.toRingHom) (originalSuzukiSecondRealValuation n)
    (fun x => by
      change C.value (a (algebraMap (MB n) (M n) x)) = _
      rw [a.commutes]
      change C.value (algebraMap F C.Ω (chartBaseInGross n κ x)) = _
      rw [C.restrictValue, grossBaseValue_scaled]) (fun _ => rfl)
  exact fun x => congrArg (fun v : Valuation (M n) NNReal => v x) he

/-- `closure_henselian_subfield` (SuzukiGrossValuedClosure.lean), from the reduced structure. -/
theorem closure_henselian_subfield_reduced (std : CompleteValuationTheoryReduced)
    (D : IntermediateField F C.Ω) [FiniteDimensional F D] :
    HenselianLocalRing (C.value.comap D.val.toRingHom).valuationSubring := by
  letI : HenselianLocalRing (grossBaseValue n).valuationSubring :=
    completeValuationTheory_laurentHenselian kbar F (RingEquiv.refl _) _ (grossBaseValue_equiv n)
  exact std.finiteHenselian F D _ _ (fun x => C.restrictValue x)

/-- `closureAlgebraicCore_lift` (SuzukiCompletedRigiditySource.lean) from `extend` alone: of
`CompleteValuationTheory` it used only `laurentHenselian` and `unique`. -/
theorem closureAlgebraicCore_lift_reduced
    (extend : ChartInertia.IsometricAutomorphismExtension)
    (s : closureAlgebraicCore n C ≃ₐ[F] closureAlgebraicCore n C) :
    ∃ t : ChartInertia.preserving (B := F) C.value,
      ∀ a : closureAlgebraicCore n C, t.val (a : C.Ω) = (s a : C.Ω) := by
  let A := closureAlgebraicCore n C
  let i : A →+* C.Ω := algebraMap A C.Ω
  have eqv : C.value.comap (i.comp s.toRingHom) = C.value.comap i := by
    apply completeValuationTheory_uniqueLaurent kbar F A (RingEquiv.refl _) (grossBaseValue n)
      (grossBaseValue_equiv n)
    · intro x
      change C.value (i (s (algebraMap F A x))) = _
      rw [s.commutes]
      exact C.restrictValue x
    · exact C.restrictValue
  have dense : Dense {x : WithAbs (valuationRealAbsoluteValue C.value) | IsAlgebraic A x.ofAbs} := by
    apply C.dense.mono
    intro x hx
    exact IsAlgebraic.tower_top A hx
  obtain ⟨t,ht,hts⟩ := extend C.value dense s.toRingEquiv
    (fun a => congrArg (fun v : Valuation A NNReal => v a) eqv)
  let u : C.Ω ≃ₐ[F] C.Ω :=
    { t with
      commutes' := fun x => (hts (algebraMap F A x)).trans (congrArg i (s.commutes x)) }
  exact ⟨⟨u, ht⟩,hts⟩

end Suzuki.GrossMonodromy

#print axioms Katz.FullFundamental.completeValuationTheory_laurentHenselian
#print axioms Katz.FullFundamental.completeValuationTheory_uniqueLaurent
#print axioms Katz.FullFundamental.completeValuationTheory_uniqueComplete
#print axioms Katz.FullFundamental.laurentCompletionTheory_unique
#print axioms Suzuki.GrossMonodromy.closure_extends_chart_reduced
#print axioms Suzuki.GrossMonodromy.closure_henselian_subfield_reduced
#print axioms Suzuki.GrossMonodromy.closureAlgebraicCore_lift_reduced
