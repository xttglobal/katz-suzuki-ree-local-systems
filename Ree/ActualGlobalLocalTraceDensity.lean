/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualGlobalLocalTrace
public import Mathlib.Data.Fintype.BigOperators

/-! Surjectivity of the local separable trace places every Laurent base
element in the closure of the original full Ree invariant field. The
Borel order is divisible by characteristic3; this proof never divides by
that order. It uses the separable trace-surjectivity theorem. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false

private theorem sum_dite_subtypes {α β : Type*} [Fintype α] [AddCommMonoid β]
    {p : α → Prop} [DecidablePred p] (f : ∀ a, p a → β) (g : ∀ a, ¬ p a → β) :
    (∑ a, dite (p a) (f a) (g a)) =
      (∑ a : {a // p a}, f a a.2) + ∑ a : {a // ¬ p a}, g a a.2 := by
  simp only [Finset.sum_dite]
  congr 1
  · exact (Equiv.subtypeEquivRight (by simp)).sum_comp
      (fun x : {x // p x} => f x x.2)
  · exact (Equiv.subtypeEquivRight (by simp)).sum_comp
      (fun x : {x // ¬ p x} => g x x.2)

private theorem completedTraceSingle
    {G I B L : Type*} [Group G] [Fintype G] [DecidableEq I]
    [Field B] [Field L] [Algebra B L] [FiniteDimensional B L] [IsGalois B L]
    (H : Subgroup G) (idx : G → I) (i0 : I)
    (factor : G → H) (r0 : H) (ρ : H →* (L ≃ₐ[B] L))
    (e : H ≃* (L ≃ₐ[B] L)) (hρ : ∀ h, ρ h = e h)
    (hi : ∀ γ, idx γ = i0 ↔ γ ∈ H)
    (hf : ∀ γ : H, factor γ.val = γ * r0) (u : L) :
    (∑ γ : G, ρ (factor γ) ((Pi.single i0 (ρ r0⁻¹ u) : I → L) (idx γ))) =
      algebraMap B L (Algebra.trace B L u) := by
  classical
  have hterm (γ : G) : ρ (factor γ) ((Pi.single i0 (ρ r0⁻¹ u) : I → L) (idx γ)) =
      if hγ : γ ∈ H then ρ (⟨γ, hγ⟩ : H) u else 0 := by
    by_cases hγ : γ ∈ H
    · rw [dif_pos hγ, (hi γ).mpr hγ, Pi.single_eq_same,
        hf (⟨γ, hγ⟩ : H), map_mul, AlgEquiv.mul_apply, map_inv,
        AlgEquiv.coe_inv, AlgEquiv.apply_symm_apply]
    · rw [dif_neg hγ, Pi.single_eq_of_ne (fun he => hγ ((hi γ).mp he)), map_zero]
  simp_rw [hterm]
  rw [sum_dite_subtypes]
  simp only [Finset.sum_const_zero, add_zero]
  rw [trace_eq_sum_automorphisms]
  exact Fintype.sum_equiv e.toEquiv (fun σ : H => ρ σ u)
    (fun σ : L ≃ₐ[B] L => σ u)
    (fun σ : H => congrArg (fun τ : L ≃ₐ[B] L => τ u) (hρ σ))

def reeMarkedIdentityValuation (n : ℕ) : ReeOriginalMarkedValuationOrbit n :=
  ⟨valuationRing n, by
    exact ⟨1, one_smul _ _⟩⟩

def reeMarkedIdentityDecomposition (n : ℕ) : ReeOriginalMarkedDecomposition n :=
  ⟨reeMarkedValuationRepresentative n (reeMarkedIdentityValuation n), by
    apply MulAction.mem_stabilizer_iff.mpr
    exact reeMarkedValuationRepresentative_spec n (reeMarkedIdentityValuation n)⟩

theorem reeInverseOrbitPoint_eq_identity (n : ℕ) (γ : ReeOriginalFullGalois n) :
    Ladic.inverseOrbitPoint (valuationRing n) γ = reeMarkedIdentityValuation n ↔
      γ ∈ ReeOriginalMarkedDecomposition n := by
  rw [Subtype.ext_iff]
  change γ⁻¹ • valuationRing n = valuationRing n ↔ γ ∈ ReeOriginalMarkedDecomposition n
  rw [← MulAction.mem_stabilizer_iff, Subgroup.inv_mem_iff]

def reeDecompositionCompletionEquiv (n : ℕ) : ReeOriginalMarkedDecomposition n ≃*
    (LaurentTower.Extension n ≃ₐ[LaurentTower.Base n] LaurentTower.Extension n) :=
  (reeBorelDecompositionEquiv n).symm.trans (LaurentTower.borelGaloisEquiv n)

theorem reeActualGlobalLocalTrace_single (n : ℕ) (u : LaurentTower.Extension n) :
    reeActualGlobalLocalTrace n
      (Pi.single (reeMarkedIdentityValuation n)
        (reeDecompositionLaurentAction n (reeMarkedIdentityDecomposition n)⁻¹ u)) =
      algebraMap (LaurentTower.Base n) (LaurentTower.Extension n)
        (Algebra.trace (LaurentTower.Base n) (LaurentTower.Extension n) u) := by
  classical
  letI : Fintype (ReeOriginalFullGalois n) := Fintype.ofFinite _
  let idx : ReeOriginalFullGalois n → ReeOriginalMarkedValuationOrbit n :=
    Ladic.inverseOrbitPoint (valuationRing n)
  let factor : ReeOriginalFullGalois n → ReeOriginalMarkedDecomposition n :=
    Ladic.inverseOrbitFactor (valuationRing n) (reeMarkedValuationRepresentative n)
      (reeMarkedValuationRepresentative_spec n)
  let r0 : ReeOriginalMarkedDecomposition n := reeMarkedIdentityDecomposition n
  let ρ : ReeOriginalMarkedDecomposition n →*
      (LaurentTower.Extension n ≃ₐ[LaurentTower.Base n] LaurentTower.Extension n) :=
    reeDecompositionLaurentAction n
  let e : ReeOriginalMarkedDecomposition n ≃*
      (LaurentTower.Extension n ≃ₐ[LaurentTower.Base n] LaurentTower.Extension n) :=
    reeDecompositionCompletionEquiv n
  have hρ (h : ReeOriginalMarkedDecomposition n) : ρ h = e h := rfl
  have hi (γ : ReeOriginalFullGalois n) : idx γ = reeMarkedIdentityValuation n ↔
      γ ∈ ReeOriginalMarkedDecomposition n := reeInverseOrbitPoint_eq_identity n γ
  have hf (γ : ReeOriginalMarkedDecomposition n) : factor γ.val = γ * r0 :=
    Subtype.ext (congrArg (fun i : ReeOriginalMarkedValuationOrbit n =>
      γ.val * reeMarkedValuationRepresentative n i)
      ((reeInverseOrbitPoint_eq_identity n γ.val).mpr γ.property))
  exact completedTraceSingle
    (G := ReeOriginalFullGalois n) (I := ReeOriginalMarkedValuationOrbit n)
    (B := LaurentTower.Base n) (L := LaurentTower.Extension n)
    (ReeOriginalMarkedDecomposition n) idx (reeMarkedIdentityValuation n)
    factor r0 ρ e hρ hi hf u

theorem reeActualLaurentBase_mem_fullInvariant_closure (n : ℕ) (b : LaurentTower.Base n) :
    algebraMap (LaurentTower.Base n) (LaurentTower.Extension n) b ∈
      closure (Set.range (reeFullInvariantLaurentEmbedding n)) := by
  obtain ⟨u, hu⟩ := Algebra.trace_surjective (LaurentTower.Base n) (LaurentTower.Extension n) b
  have h := reeActualGlobalLocalTrace_mem_closure n
    (Pi.single (reeMarkedIdentityValuation n)
      (reeDecompositionLaurentAction n (reeMarkedIdentityDecomposition n)⁻¹ u))
  rw [reeActualGlobalLocalTrace_single, hu] at h
  exact h

end Ree.RationalEquationField
