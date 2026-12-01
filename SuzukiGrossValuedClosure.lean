/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyNormalizedField
import Suzuki.LaurentValuations

/-! Real-valued normalization of the common completed field used at the
wild Gross point. Unit rescaling of the Laurent coordinate preserves the
particular real value inherited from the second extension. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open Ladic

local notation "kbar" => GeometricConstants
local notation "F" => LaurentSeries kbar
local notation "B" => InertiaPoint.Base
local notation "M" => SecondExtension kbar

def markedBaseValue (n : ℕ) : Valuation (B n) NNReal :=
  (originalSuzukiSecondRealValuation n).comap (algebraMap (B n) (M n))

def grossBaseValue (n : ℕ) : Valuation F NNReal :=
  (markedBaseValue n).comap (chartBaseInGross n 1).symm.toRingHom

theorem markedBaseValue_equiv (n : ℕ) :
    (markedBaseValue n).IsEquiv (tameValuation kbar n (geometricFiniteEmbedding n)) := by
  intro x y
  exact ((discreteRealValuation_isEquiv (secondValuation kbar n)) _ _).symm.trans
    (Valuation.HasExtension.val_map_le_iff (tameValuation kbar n (geometricFiniteEmbedding n))
      (secondValuation kbar n) x y)

theorem scaledBase_discrete (n : ℕ) (κ : kbarˣ) (x : B n) :
    Valued.v (chartBaseInGross n κ x) = tameValuation kbar n (geometricFiniteEmbedding n) x :=
  laurentScaling_value kbar κ⁻¹ _

theorem grossBaseValue_equiv (n : ℕ) :
    (grossBaseValue n).IsEquiv (Valued.v : Valuation F (WithZero (Multiplicative ℤ))) := by
  intro x y
  refine (markedBaseValue_equiv n ((chartBaseInGross n 1).symm x) ((chartBaseInGross n 1).symm y)).trans ?_
  rw [← scaledBase_discrete n 1, ← scaledBase_discrete n 1,
    AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- This equality holds for the same real valuation for every Gross
normalization scalar, including one selected after the closure is chosen. -/
theorem grossBaseValue_scaled (n : ℕ) (κ : kbarˣ) (x : B n) :
    grossBaseValue n (chartBaseInGross n κ x) = markedBaseValue n x := by
  change markedBaseValue n ((chartBaseInGross n 1).symm (chartBaseInGross n κ x)) = _
  apply (markedBaseValue_equiv n).eq_iff.mpr
  rw [← scaledBase_discrete n 1, AlgEquiv.apply_symm_apply, scaledBase_discrete n κ]

/-- The usual completion of an algebraic closure, with its extended absolute
value. Algebraic elements over the specified base are dense by construction. -/
structure GeometricValuedClosure {K : Type} [Field K] (w : Valuation K NNReal) where
  Ω : Type
  [field : Field Ω]
  [algebra : Algebra K Ω]
  [closed : IsAlgClosed Ω]
  value : Valuation Ω NNReal
  [nontrivial : value.IsNontrivial]
  [complete : CompleteSpace (WithAbs (valuationRealAbsoluteValue value))]
  restrictValue (x : K) : value (algebraMap K Ω x) = w x
  dense : Dense {x : WithAbs (valuationRealAbsoluteValue value) | IsAlgebraic K x.ofAbs}

attribute [instance] GeometricValuedClosure.field GeometricValuedClosure.algebra
  GeometricValuedClosure.closed GeometricValuedClosure.nontrivial GeometricValuedClosure.complete

/-- Standard field-theoretic inputs. The absolute value of a complete
discretely valued field extends uniquely to each algebraic extension.
The first assertion is the completed algebraic closure theorem. -/
structure CompleteValuationTheory : Prop where
  closure (K : Type) [Field K] (w : Valuation K NNReal) [w.IsNontrivial] :
    Nonempty (GeometricValuedClosure w)
  unique (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (w : Valuation K NNReal) [HenselianLocalRing w.valuationSubring]
    (v₁ v₂ : Valuation L NNReal)
    (h₁ : ∀ x, v₁ (algebraMap K L x) = w x)
    (h₂ : ∀ x, v₂ (algebraMap K L x) = w x) : v₁ = v₂
  laurentHenselian (k K : Type) [Field k] [Field K] (e : K ≃+* LaurentSeries k)
    (w : Valuation K NNReal) (hw : w.IsEquiv (Valued.v.comap e.toRingHom)) :
    HenselianLocalRing w.valuationSubring
  finiteHenselian (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (w : Valuation K NNReal) [HenselianLocalRing w.valuationSubring]
    (v : Valuation L NNReal) (h : ∀ x, v (algebraMap K L x) = w x) :
    HenselianLocalRing v.valuationSubring

theorem grossBaseValue_nontrivial (n : ℕ) : (grossBaseValue n).IsNontrivial :=
  Valuation.isNontrivial_of_isEquiv (grossBaseValue_equiv n).symm
    ⟨localS kbar, by rw [localS_valuation]; simp, by rw [localS_valuation]; simp⟩

def grossGeometricClosure (n : ℕ) (std : CompleteValuationTheory) :
    GeometricValuedClosure (grossBaseValue n) := by
  letI := grossBaseValue_nontrivial n
  exact (std.closure F (grossBaseValue n)).some

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))

theorem closure_extends_laurent :
    (Valued.v : Valuation F (WithZero (Multiplicative ℤ))).HasExtension C.value := by
  constructor
  intro x y
  exact ((grossBaseValue_equiv n x y).symm).trans (by
    change _ ↔ C.value (algebraMap F C.Ω x) ≤ C.value (algebraMap F C.Ω y)
    rw [C.restrictValue, C.restrictValue])

/-- Every embedding over the normalized chart base is an isometry with the
specific normalization used by the integral Fourier model. -/
theorem closure_extends_chart (κ : kbarˣ) (std : CompleteValuationTheory)
    (a : letI := scaledChartBaseAlgebra n κ C.Ω
      M n →ₐ[B n] C.Ω) : ∀ x, C.value (a x) = originalSuzukiSecondRealValuation n x := by
  letI := scaledChartBaseAlgebra n κ C.Ω
  letI : HenselianLocalRing (markedBaseValue n).valuationSubring :=
    std.laurentHenselian kbar (B n) (chartBaseInGross n κ).toRingEquiv (markedBaseValue n)
      (by intro x y; exact (markedBaseValue_equiv n x y).trans (by
            change _ ↔ Valued.v (chartBaseInGross n κ x) ≤ Valued.v (chartBaseInGross n κ y)
            rw [scaledBase_discrete, scaledBase_discrete]))
  have he := std.unique (B n) (M n) (markedBaseValue n)
    (C.value.comap a.toRingHom) (originalSuzukiSecondRealValuation n)
    (fun x => by
      change C.value (a (algebraMap (B n) (M n) x)) = _
      rw [a.commutes]
      change C.value (algebraMap F C.Ω (chartBaseInGross n κ x)) = _
      rw [C.restrictValue, grossBaseValue_scaled]) (fun _ => rfl)
  exact fun x => congrArg (fun v : Valuation (M n) NNReal => v x) he

def closure_chart_embedding (κ : kbarˣ) : letI := scaledChartBaseAlgebra n κ C.Ω
    M n →ₐ[B n] C.Ω := by
  letI := scaledChartBaseAlgebra n κ C.Ω
  exact Classical.choice <| IntermediateField.nonempty_algHom_of_adjoin_splits
    (fun x _ => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩)
    (IntermediateField.adjoin_univ (B n) (M n))

section Transport
variable {K R L Ω : Type} [Field K] [Field R] [Field L] [Field Ω]
  [Algebra K Ω] [Algebra R L]
  (d : R ≃+* K) (f : L →+* Ω)
  (hf : ∀ x, f (algebraMap R L x) = algebraMap K Ω (d x))

private abbrev transportedAlgebra : Algebra K L :=
  ((algebraMap R L).comp d.symm.toRingHom).toAlgebra

include hf in
private theorem transport_commutes (x : K) :
    letI := transportedAlgebra (L := L) d
    f (algebraMap K L x) = algebraMap K Ω x := by
  change f (algebraMap R L (d.symm x)) = _
  rw [hf, RingEquiv.apply_symm_apply]

include hf in
private theorem transport_finite_range [FiniteDimensional R L] (U : IntermediateField K Ω)
    (hU : (U : Set Ω) = Set.range f) : FiniteDimensional K U := by
  letI := transportedAlgebra (L := L) d
  letI : Algebra R K := d.toRingHom.toAlgebra
  letI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq (fun x => by
    change algebraMap R L x = algebraMap R L (d.symm (d x))
    rw [RingEquiv.symm_apply_apply])
  letI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite R K L
  let φ : L →ₐ[K] Ω := { f with commutes' := transport_commutes d f hf }
  have he : U = φ.fieldRange := SetLike.coe_injective hU
  rw [he]
  exact Module.Finite.of_surjective φ.equivFieldRange.toLinearMap φ.equivFieldRange.surjective

include hf in
private theorem transport_dense (v : Valuation Ω NNReal)
    (h : Dense {x : WithAbs (valuationRealAbsoluteValue v) | IsAlgebraic K x.ofAbs}) :
    letI := f.toAlgebra
    Dense {x : WithAbs (valuationRealAbsoluteValue v) | IsAlgebraic L x.ofAbs} := by
  letI := f.toAlgebra
  letI := transportedAlgebra (L := L) d
  letI : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq (fun x =>
    (transport_commutes d f hf x).symm)
  exact h.mono (fun _ hx => IsAlgebraic.tower_top L hx)

end Transport

section Embedding
variable (κ : kbarˣ) (a : letI := scaledChartBaseAlgebra n κ C.Ω
  M n →ₐ[B n] C.Ω)

theorem chartScalarTower :
    letI aBase := scaledChartBaseAlgebra n κ C.Ω
    letI aM := a.toRingHom.toAlgebra
    @IsScalarTower (B n) (M n) C.Ω (inferInstance : Algebra (B n) (M n)).toSMul
      aM.toSMul aBase.toSMul := by
  letI := scaledChartBaseAlgebra n κ C.Ω
  letI := a.toRingHom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq' a.comp_algebraMap.symm

theorem closure_dense_chart :
    letI := scaledChartBaseAlgebra n κ C.Ω
    letI := a.toRingHom.toAlgebra
    Dense {x : WithAbs (valuationRealAbsoluteValue C.value) | IsAlgebraic (M n) x.ofAbs} := by
  letI := scaledChartBaseAlgebra n κ C.Ω
  exact transport_dense (chartBaseInGross n κ).toRingEquiv a.toRingHom a.commutes C.value C.dense

theorem closure_henselian_subfield (std : CompleteValuationTheory) (D : IntermediateField F C.Ω)
    [FiniteDimensional F D] : HenselianLocalRing (C.value.comap D.val.toRingHom).valuationSubring := by
  letI : HenselianLocalRing (grossBaseValue n).valuationSubring :=
    std.laurentHenselian kbar F (RingEquiv.refl _) _ (grossBaseValue_equiv n)
  exact std.finiteHenselian F D _ _ (fun x => C.restrictValue x)

theorem embeddedChart_finite [CharP C.Ω 2] : FiniteDimensional F (embeddedChartField n κ a) := by
  letI := scaledChartBaseAlgebra n κ C.Ω
  exact transport_finite_range (chartBaseInGross n κ).toRingEquiv a.toRingHom a.commutes _
    (chartFieldSetOverGross n κ C.Ω a)

end Embedding

instance closure_charTwo : CharP C.Ω 2 :=
  charP_of_injective_ringHom (algebraMap F C.Ω).injective 2

theorem closure_henselian_range (std : CompleteValuationTheory) {L : Type} [Field L]
    [Algebra F L] [FiniteDimensional F L] (i : L →ₐ[F] C.Ω) :
    HenselianLocalRing (C.value.comap i.fieldRange.val.toRingHom).valuationSubring := by
  letI : FiniteDimensional F i.fieldRange :=
    Module.Finite.of_surjective i.equivFieldRange.toLinearMap i.equivFieldRange.surjective
  exact closure_henselian_subfield n C std i.fieldRange

/-- Choose the Gross closure first. For the scalar subsequently selected by
the local field comparison, one and the same embedding satisfies both the
Henselian comparison and all metric requirements of specialization. -/
theorem normalizedClosure_fields (hn : 1 ≤ n) (std : CompleteValuationTheory)
    {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L]
    (plane : GrossPlaneCoordinates (k := kbar) (L := L) n) (i : L →ₐ[F] C.Ω) :
    ∃ κ : kbarˣ,
      letI := scaledChartBaseAlgebra n κ C.Ω
      let a := closure_chart_embedding n C κ
      letI := a.toRingHom.toAlgebra
      (embeddedChartField n κ a).val.fieldRange = i.fieldRange ∧
      (∀ x, C.value (a x) = originalSuzukiSecondRealValuation n x) ∧
      Dense {x : WithAbs (valuationRealAbsoluteValue C.value) | IsAlgebraic (M n) x.ofAbs} := by
  letI := closure_extends_laurent n C
  obtain ⟨κ, normalized⟩ := normalizedChartFields n hn plane i C.value
    (closure_henselian_range n C std i)
  refine ⟨κ, ?_⟩
  letI := scaledChartBaseAlgebra n κ C.Ω
  let a := closure_chart_embedding n C κ
  letI := embeddedChart_finite n C κ a
  exact ⟨normalized a (closure_henselian_subfield n C std (embeddedChartField n κ a)),
    closure_extends_chart n C κ std a, closure_dense_chart n C κ a⟩

end Suzuki.GrossMonodromy
