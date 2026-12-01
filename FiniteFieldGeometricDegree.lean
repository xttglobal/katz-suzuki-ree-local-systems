/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Ladic.FiniteFieldKrullFrobeniusDensity

/-! The geometric degree identifies the absolute Galois group of a
finite field with the profinite completion of the integers, sending
inverse Frobenius to one. Injectivity uses an extension of every
positive degree inside the given algebraic closure. -/
noncomputable section
namespace Katz.FiniteFieldDegree
open CategoryTheory ProfiniteGrp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
local notation "Z" => Multiplicative ℤ
local notation "Zgrp" => GrpCat.of Z
local notation "Zhat" => ProfiniteCompletion.completion Zgrp
local notation "η" => ProfiniteCompletion.etaFn Zgrp
local notation "gen" => Multiplicative.ofAdd (1 : ℤ)

variable (k Ω : Type) [Field k] [Fintype k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
local notation "G" => Gal(Ω/k)
local notation "F" => (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω)⁻¹
local instance : IsGalois k Ω := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

private def powers : Zgrp ⟶ GrpCat.of (InfiniteGalois.profiniteGalGrp k Ω) :=
  GrpCat.ofHom (zpowersHom G F)

private def fromIntegers : Zhat ⟶ InfiniteGalois.profiniteGalGrp k Ω :=
  ProfiniteCompletion.lift (powers k Ω)

private theorem fromIntegers_at (m : Z) :
    fromIntegers k Ω (η m) = F ^ m.toAdd :=
  ConcreteCategory.congr_hom (ProfiniteCompletion.lift_eta (powers k Ω)) m

private theorem fromIntegers_onto : Function.Surjective (fromIntegers k Ω) := by
  have closed : IsClosed (Set.range (fromIntegers k Ω)) :=
    (isCompact_range (fromIntegers k Ω).hom.continuous).isClosed
  have dense : Dense (Subgroup.zpowers F : Set G) := by
    rw [Subgroup.zpowers_inv]
    exact Ladic.finiteFieldKrullFrobenius_zpowers_dense k Ω
  have contains : (Subgroup.zpowers F : Set G) ⊆ Set.range (fromIntegers k Ω) := by
    intro a ha
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    exact ⟨η (Multiplicative.ofAdd j), fromIntegers_at k Ω _⟩
  exact fun a => closure_minimal contains closed (dense a)

private theorem hasExtension (m : ℕ) [NeZero m] :
    ∃ E : IntermediateField k Ω, Module.Finite k E ∧ Module.finrank k E = m := by
  let ⟨p,hp⟩ := CharP.exists k
  letI : CharP k p := hp
  letI : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let L := FiniteField.Extension k p m
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  let i : L →ₐ[k] Ω := IsAlgClosed.lift
  refine ⟨i.fieldRange, Module.Finite.equiv i.equivFieldRange.toLinearEquiv, ?_⟩
  exact i.equivFieldRange.toLinearEquiv.finrank_eq.symm.trans (FiniteField.finrank_extension k p m)

private theorem fromIntegers_injective : Function.Injective (fromIntegers k Ω) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  apply Subtype.ext
  funext H
  let Q := Z ⧸ H.toSubgroup
  let q : Z →* Q := QuotientGroup.mk' H.toSubgroup
  let m := orderOf (q gen)
  letI : NeZero m := ⟨(orderOf_pos (q gen)).ne'⟩
  obtain ⟨E, finite, size⟩ := hasExtension k Ω m
  letI : Module.Finite k E := finite
  letI : Finite E := Module.finite_of_finite k
  let r : G →* Gal(E/k) := AlgEquiv.restrictNormalHom E
  have restricts : r F = (FiniteField.frobeniusAlgEquivOfAlgebraic k E)⁻¹ := by
    rw [map_inv]
    congr 1
    ext a
    change ((AlgEquiv.restrictNormalHom E (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω)) a : Ω) = _
    rw [AlgEquiv.restrictNormalHom_apply]
    rfl
  have order : orderOf (r F) = m := by
    rw [restricts, orderOf_inv, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, size]
  let projection := (ProfiniteGrp.limitCone (ProfiniteCompletion.diagram Zgrp)).π.app H
  have detects (a : Zhat) : r (fromIntegers k Ω a) = 1 → projection a = 1 := by
    refine (ProfiniteCompletion.denseRange Zgrp).induction_on
      (p := fun z => r (fromIntegers k Ω z) = 1 → projection z = 1) a ?_ ?_
    · apply isClosed_imp
      · exact (isOpen_discrete ({1} : Set Gal(E/k))).preimage
          ((InfiniteGalois.restrictNormalHom_continuous E).comp (fromIntegers k Ω).hom.continuous)
      · exact isClosed_eq projection.hom.continuous continuous_const
    · intro j hj
      rw [fromIntegers_at, map_zpow] at hj
      have div := orderOf_dvd_iff_zpow_eq_one.mpr hj
      rw [order] at div
      have same : q j = (q gen)^(@Multiplicative.toAdd ℤ j) := by
        rw [← map_zpow]
        apply congrArg q
        apply Multiplicative.toAdd.injective
        simp
        change (@Multiplicative.toAdd ℤ j) = (@Multiplicative.toAdd ℤ j) * (1 : ℤ)
        rw [mul_one]
      change q j = 1
      rw [same]
      exact orderOf_dvd_iff_zpow_eq_one.mp div
  exact detects x (by rw [hx, map_one])

def geometricDegree : G ≃ₜ* Zhat := by
  let f := fromIntegers k Ω
  let e := MulEquiv.ofBijective f.hom.toMonoidHom ⟨fromIntegers_injective k Ω, fromIntegers_onto k Ω⟩
  let h := e.toEquiv.toHomeomorphOfContinuousClosed f.hom.continuous f.hom.continuous.isClosedMap
  exact { e.symm with continuous_toFun := h.symm.continuous, continuous_invFun := f.hom.continuous }

theorem geometricDegree_frobenius : geometricDegree k Ω F = η gen := by
  apply (geometricDegree k Ω).symm.injective
  rw [ContinuousMulEquiv.symm_apply_apply]
  change F = fromIntegers k Ω (η gen)
  rw [fromIntegers_at]
  change F = F ^ (1 : ℤ)
  rw [zpow_one]

end Katz.FiniteFieldDegree
