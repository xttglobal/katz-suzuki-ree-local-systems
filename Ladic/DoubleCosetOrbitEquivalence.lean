/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Setoid.Basic
public import Mathlib.Tactic.Group

/-! The double-coset quotient H\G/K is the orbit quotient of G/K
under the restricted left H-action. -/

@[expose] public noncomputable section
namespace Ladic
variable {G : Type*} [Group G]

def cosetOrbitRepresentative (H K : Subgroup G) (g : G) :
    Quotient (MulAction.orbitRel H (G ⧸ K)) :=
  Quotient.mk _ (g : G ⧸ K)

theorem cosetOrbitRepresentative_surjective (H K : Subgroup G) :
    Function.Surjective (cosetOrbitRepresentative H K) := by
  intro x
  induction x using Quotient.inductionOn with
  | h x =>
    induction x using Quotient.inductionOn with
    | h g => exact ⟨g, rfl⟩

theorem cosetOrbitRepresentative_eq_iff (H K : Subgroup G) (a b : G) :
    cosetOrbitRepresentative H K a = cosetOrbitRepresentative H K b ↔
      DoubleCoset.setoid (H : Set G) K a b := by
  rw [cosetOrbitRepresentative, cosetOrbitRepresentative, Quotient.eq]
  change (∃ h : H, h • (b : G ⧸ K) = (a : G ⧸ K)) ↔ _
  constructor
  · rintro ⟨h, hh⟩
    have hk : (h.val * b)⁻¹ * a ∈ K := QuotientGroup.eq.mp hh
    apply (DoubleCoset.setoid (H : Set G) K).symm
    apply DoubleCoset.rel_iff.mpr
    refine ⟨h.val, h.property, (h.val * b)⁻¹ * a, hk, ?_⟩
    group
  · intro hrel
    obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hrel
    refine ⟨⟨h⁻¹, H.inv_mem hh⟩, ?_⟩
    apply QuotientGroup.eq.mpr
    change (h⁻¹ * (h * a * k))⁻¹ * a ∈ K
    have he : (h⁻¹ * (h * a * k))⁻¹ * a = k⁻¹ := by group
    rw [he]
    exact K.inv_mem hk

def doubleCosetOrbitEquiv (H K : Subgroup G) :
    DoubleCoset.Quotient (H : Set G) K ≃
      Quotient (MulAction.orbitRel H (G ⧸ K)) :=
  (Quotient.congrRight (fun a b => (cosetOrbitRepresentative_eq_iff H K a b).symm)).trans
    (Setoid.quotientKerEquivOfSurjective (cosetOrbitRepresentative H K)
      (cosetOrbitRepresentative_surjective H K))

theorem doubleCosetOrbitEquiv_mk (H K : Subgroup G) (g : G) :
    doubleCosetOrbitEquiv H K (DoubleCoset.mk H K g) =
      Quotient.mk _ (g : G ⧸ K) := rfl

theorem doubleCosetOrbitEquiv_symm_mk (H K : Subgroup G) (g : G) :
    (doubleCosetOrbitEquiv H K).symm (Quotient.mk _ (g : G ⧸ K)) =
      DoubleCoset.mk H K g := by
  rw [← doubleCosetOrbitEquiv_mk, Equiv.symm_apply_apply]

def subgroupOrbitQuotientCongr {X : Type*} [MulAction G X]
    (H K : Subgroup G) (h : H = K) :
    Quotient (MulAction.orbitRel H X) ≃ Quotient (MulAction.orbitRel K X) :=
  Equiv.cast (congrArg (fun J : Subgroup G => Quotient (MulAction.orbitRel J X)) h)

theorem conjugate_stabilizes_of_inverse {X : Type*} [MulAction G X]
    (g h : G) (x : X) (hx : h • (g⁻¹ • x) = g⁻¹ • x) :
    (g * h * g⁻¹) • x = x := by
  rw [mul_smul, mul_smul, hx, smul_inv_smul]

end Ladic
