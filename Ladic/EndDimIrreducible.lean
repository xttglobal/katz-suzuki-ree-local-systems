/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Maschke

@[expose] public noncomputable section

/-! General finite-group irreducibility from a one-dimensional commutant. -/

namespace Ladic

open Representation Module

section

variable {E V G : Type} [Field E] [AddCommGroup V] [Module E V]
  [Group G] (ρ : Representation E G V)

theorem id_mem_endInvariants : (LinearMap.id : V →ₗ[E] V) ∈ (linHom ρ ρ).invariants := by
  intro g
  rw [linHom_apply]
  ext v
  simp [← Module.End.mul_apply, ← map_mul]

/-- The projection onto a subrepresentation along an equivariant complement is
an equivariant endomorphism. -/
theorem projection_mem_endInvariants {W W' : Subrepresentation ρ}
    (hc : IsCompl W.toSubmodule W'.toSubmodule) :
    W.toSubmodule.projection W'.toSubmodule hc ∈ (linHom ρ ρ).invariants := by
  intro g
  rw [linHom_apply]
  ext v
  show ρ g (W.toSubmodule.projection W'.toSubmodule hc (ρ g⁻¹ v)) =
    W.toSubmodule.projection W'.toSubmodule hc v
  have hgg : ρ g (ρ g⁻¹ v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp
    (show ρ g⁻¹ v ∈ W.toSubmodule ⊔ W'.toSubmodule by
      rw [hc.sup_eq_top]; trivial)
  have hga : ρ g a ∈ W.toSubmodule := W.apply_mem_toSubmodule g ha
  have hgb : ρ g b ∈ W'.toSubmodule := W'.apply_mem_toSubmodule g hb
  have hv : v = ρ g a + ρ g b := by rw [← hgg, ← hab, map_add]
  have hleft : W.toSubmodule.projection W'.toSubmodule hc (a + b) = a := by
    rw [map_add, Submodule.projection_apply_of_mem_left hc ha,
      Submodule.projection_apply_of_mem_right hc hb, add_zero]
  have hright : W.toSubmodule.projection W'.toSubmodule hc v = ρ g a := by
    rw [hv, map_add, Submodule.projection_apply_of_mem_left hc hga,
      Submodule.projection_apply_of_mem_right hc hgb, add_zero]
  rw [← hab, hleft, hright]

variable [Fintype G] [Invertible (Nat.card G : E)] [Nontrivial V]

/-- **Irreducibility from `dim End(V)^G = 1`.** -/
theorem isIrreducible_of_endDim_eq_one
    (h : Module.finrank E ↥((linHom ρ ρ).invariants) = 1) : ρ.IsIrreducible := by
  haveI : IsSemisimpleRepresentation ρ := inferInstance
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hidne : (⟨LinearMap.id, id_mem_endInvariants ρ⟩ :
      ↥((linHom ρ ρ).invariants)) ≠ 0 := by
    intro hc
    have hzero : (LinearMap.id : V →ₗ[E] V) = 0 := congrArg Subtype.val hc
    exact hx (by simpa using congrFun (congrArg (fun f : V →ₗ[E] V => (f : V → V)) hzero) x)
  have hspan := (finrank_eq_one_iff_of_nonzero' _ hidne).mp h
  have hnt : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥, ⊤, fun hc => absurd (congrArg Subrepresentation.toSubmodule hc) bot_ne_top⟩
  refine ⟨fun W => ?_⟩
  by_contra hcon
  obtain ⟨hWb, hWt⟩ := not_or.mp hcon
  obtain ⟨W', hcW⟩ := ComplementedLattice.exists_isCompl W
  have hc : IsCompl W.toSubmodule W'.toSubmodule := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · exact congrArg Subrepresentation.toSubmodule (disjoint_iff.mp hcW.disjoint)
    · exact congrArg Subrepresentation.toSubmodule (codisjoint_iff.mp hcW.codisjoint)
  obtain ⟨c, hcv⟩ := hspan ⟨_, projection_mem_endInvariants ρ hc⟩
  have hproj : (c • LinearMap.id : V →ₗ[E] V) =
      W.toSubmodule.projection W'.toSubmodule hc := congrArg Subtype.val hcv
  have hWne : ∃ w ∈ W.toSubmodule, w ≠ 0 := by
    by_contra hW0
    refine hWb (Subrepresentation.toSubmodule_injective
      (le_antisymm (fun y hy => (Submodule.mem_bot E).mpr ?_) bot_le))
    by_contra hy0
    exact hW0 ⟨y, hy, hy0⟩
  obtain ⟨w, hw, hwne⟩ := hWne
  have hc1 : c = 1 := by
    have hval := congrFun (congrArg (fun f : V →ₗ[E] V => (f : V → V)) hproj) w
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq] at hval
    rw [Submodule.projection_apply_of_mem_left hc hw] at hval
    rcases smul_eq_zero.mp (show (c - 1) • w = 0 by rw [sub_smul, one_smul, hval, sub_self])
      with hzero | hzero
    · exact sub_eq_zero.mp hzero
    · exact absurd hzero hwne
  refine hWt (Subrepresentation.toSubmodule_injective (le_antisymm le_top fun v _ => ?_))
  have hval := congrFun (congrArg (fun f : V →ₗ[E] V => (f : V → V)) hproj) v
  simp only [hc1, one_smul, LinearMap.id_coe, id_eq] at hval
  rw [hval]
  exact Submodule.projection_apply_mem hc v

end

end Ladic
