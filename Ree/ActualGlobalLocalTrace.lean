/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualMarkedCompletedWeakApproximation
public import Ree.ActualDecompositionCompletionAction
public import Ladic.OrbitDecompositionFactor
public import Mathlib.RingTheory.Trace.Basic

/-! The original full invariant-field Galois trace extends continuously
from the simultaneous completed weak-approximation product. Its values
therefore belong to the closure of the original full invariant field.
Surjectivity onto the Laurent base is the remaining density step. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
set_option backward.isDefEq.respectTransparency false
open scoped Pointwise

private theorem galoisTraceSum {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E] [i : Fintype (E ≃ₐ[K] E)] (x : E) :
    algebraMap K E (Algebra.trace K E x) = ∑ σ : E ≃ₐ[K] E, σ x := by
  cases Subsingleton.elim i (AlgEquiv.fintype K E)
  exact trace_eq_sum_automorphisms x

private theorem completedGaloisTraceDiagonal
    {K E B L I : Type*} [Field K] [Field E] [Field B] [Field L]
    [Algebra K E] [Algebra B L] [FiniteDimensional K E] [IsGalois K E]
    [Fintype (E ≃ₐ[K] E)]
    (j : E →+* L) (r : I → E ≃ₐ[K] E) (idx : (E ≃ₐ[K] E) → I)
    (H : Subgroup (E ≃ₐ[K] E)) (factor : (E ≃ₐ[K] E) → H)
    (ρ : H →* (L ≃ₐ[B] L))
    (hfactor : ∀ γ, (factor γ).val = γ * r (idx γ))
    (hcomm : ∀ h x, ρ h (j x) = j (h.val x)) (x : E) :
    (∑ γ : E ≃ₐ[K] E, ρ (factor γ) (j ((r (idx γ))⁻¹ x))) =
      j (algebraMap K E (Algebra.trace K E x)) := by
  rw [galoisTraceSum, map_sum]
  apply Finset.sum_congr rfl
  intro γ hγ
  rw [hcomm, hfactor]
  apply congrArg j
  simp only [AlgEquiv.mul_apply, AlgEquiv.coe_inv, AlgEquiv.apply_symm_apply]

abbrev ReeOriginalFullGalois (n : ℕ) := embeddedField n ≃ₐ[reeInvariantField n] embeddedField n

def reeActualGlobalLocalTrace (n : ℕ)
    (z : (i : ReeOriginalMarkedValuationOrbit n) → LaurentTower.Extension n) :
    LaurentTower.Extension n := by
  letI : Fintype (ReeOriginalFullGalois n) := Fintype.ofFinite _
  exact ∑ γ : ReeOriginalFullGalois n, reeDecompositionLaurentAction n
    (Ladic.inverseOrbitFactor (valuationRing n) (reeMarkedValuationRepresentative n)
      (reeMarkedValuationRepresentative_spec n) γ)
    (z (Ladic.inverseOrbitPoint (valuationRing n) γ))

theorem reeActualGlobalLocalTrace_continuous (n : ℕ) :
    Continuous (reeActualGlobalLocalTrace n) := by
  letI : Fintype (ReeOriginalFullGalois n) := Fintype.ofFinite _
  letI : IsUniformAddGroup (LaurentTower.Extension n) := (LaurentTower.valued n).toIsUniformAddGroup
  letI : ContinuousAdd (LaurentTower.Extension n) := ⟨uniformContinuous_add.continuous⟩
  apply continuous_finsetSum
  intro γ hγ
  exact (reeDecompositionLaurentAction_continuous n _).comp (continuous_apply _)

theorem reeActualGlobalLocalTrace_diagonal (n : ℕ) (x : embeddedField n) :
    reeActualGlobalLocalTrace n (reeMarkedCompletedDiagonal n x) =
      ((algebraMap (reeInvariantField n) (embeddedField n)
        (Algebra.trace (reeInvariantField n) (embeddedField n) x)) : LaurentTower.Extension n) := by
  letI : Fintype (ReeOriginalFullGalois n) := Fintype.ofFinite _
  letI : FiniteDimensional (reeInvariantField n) (embeddedField n) := reeInvariantField_finite n
  letI : IsGalois (reeInvariantField n) (embeddedField n) := reeInvariantField_galois n
  let j : embeddedField n →+* LaurentTower.Extension n := {
    toFun := fun y => y.val
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  let idx : ReeOriginalFullGalois n → ReeOriginalMarkedValuationOrbit n :=
    Ladic.inverseOrbitPoint (valuationRing n)
  let r : ReeOriginalMarkedValuationOrbit n → ReeOriginalFullGalois n :=
    reeMarkedValuationRepresentative n
  let factor : ReeOriginalFullGalois n → ReeOriginalMarkedDecomposition n :=
    Ladic.inverseOrbitFactor (valuationRing n) r (reeMarkedValuationRepresentative_spec n)
  have hfactor (γ : ReeOriginalFullGalois n) : (factor γ).val = γ * r (idx γ) := rfl
  have hcomm (h : ReeOriginalMarkedDecomposition n) (y : embeddedField n) :
      reeDecompositionLaurentAction n h (j y) = j (h.val y) :=
    reeDecompositionLaurentAction_commutes n h y
  exact completedGaloisTraceDiagonal
    (K := reeInvariantField n) (E := embeddedField n)
    (B := LaurentTower.Base n) (L := LaurentTower.Extension n)
    (I := ReeOriginalMarkedValuationOrbit n)
    j r idx (ReeOriginalMarkedDecomposition n) factor (reeDecompositionLaurentAction n)
    hfactor hcomm x

def reeFullInvariantLaurentEmbedding (n : ℕ) : reeInvariantField n →+* LaurentTower.Extension n :=
  (embeddedField n).toSubfield.subtype.comp (reeInvariantField n).toSubfield.subtype

theorem reeActualGlobalLocalTrace_mem_closure (n : ℕ)
    (z : (i : ReeOriginalMarkedValuationOrbit n) → LaurentTower.Extension n) :
    reeActualGlobalLocalTrace n z ∈ closure (Set.range (reeFullInvariantLaurentEmbedding n)) := by
  have hz := (reeMarkedCompletedDiagonal_denseRange n) z
  apply closure_mono (s := reeActualGlobalLocalTrace n '' Set.range (reeMarkedCompletedDiagonal n)) ?_
    (mem_closure_image (reeActualGlobalLocalTrace_continuous n).continuousAt hz)
  rintro y ⟨_, ⟨x, rfl⟩, rfl⟩
  refine ⟨Algebra.trace (reeInvariantField n) (embeddedField n) x, ?_⟩
  exact (reeActualGlobalLocalTrace_diagonal n x).symm

end Ree.RationalEquationField
