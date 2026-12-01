/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiOuterCodimension
import Suzuki.BorelExtension
import Mathlib.FieldTheory.Normal.Basic

/-! The quotient used by the Suzuki dimension argument is restriction to
the normal extension of the tame parameter field. Work with the
valuation-preserving automorphisms of the geometric field. -/
noncomputable section
namespace Suzuki.ChartInertia
open Module
set_option autoImplicit false

variable {B M Ω Γ₀ : Type*} [Field B] [Field M] [Field Ω]
  [Algebra B M] [Algebra M Ω] [Algebra B Ω] [IsScalarTower B M Ω]
  [Normal B M] [LinearOrderedCommMonoidWithZero Γ₀]
variable (v : Valuation Ω Γ₀)

def preserving : Subgroup (Ω ≃ₐ[B] Ω) where
  carrier := {σ | ∀ x, v (σ x) = v x}
  one_mem' _ := rfl
  mul_mem' := fun {g h} hg hh x => (hg (h x)).trans (hh x)
  inv_mem' := fun {g} hg x => (by simpa using (hg (g.symm x)).symm)

def restriction : preserving (B := B) v →* (M ≃ₐ[B] M) :=
  (AlgEquiv.restrictNormalHom M).comp (preserving v).subtype

def overIntermediate (σ : (restriction (B := B) (M := M) v).ker) : Ω ≃ₐ[M] Ω where
  __ := σ.val.val.toRingEquiv
  commutes' x := by
    have h := σ.val.val.restrictNormal_commutes M x
    have hr : σ.val.val.restrictNormal M = 1 := σ.property
    rw [hr] at h
    exact h.symm

theorem lift_preserves (σ : (restriction (B := B) (M := M) v).ker) (x : Ω) :
    v (overIntermediate v σ x) = v x :=
  σ.val.property x

/-- An inertia representation that is trivial on the kernel of the
specified restriction descends to the Suzuki Borel image. -/
def onRestrictionImage {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (ρ : Representation E (preserving (B := B) v) V)
    (fixes : ∀ (s : (restriction (B := B) (M := M) v).ker) x, ρ s.val x = x) :
    Representation E (restriction (B := B) (M := M) v).range V :=
  (QuotientGroup.lift _ ρ (fun s hs => LinearMap.ext (fixes ⟨s, hs⟩))).comp
    (QuotientGroup.quotientKerEquivRange (restriction (B := B) (M := M) v)).symm.toMonoidHom

theorem onRestrictionImage_comp {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (ρ : Representation E (preserving (B := B) v) V)
    (fixes : ∀ (s : (restriction (B := B) (M := M) v).ker) x, ρ s.val x = x)
    (s : preserving (B := B) v) :
    onRestrictionImage v ρ fixes ((restriction (B := B) (M := M) v).rangeRestrict s) = ρ s := by
  change (QuotientGroup.lift _ ρ (fun t ht => LinearMap.ext (fixes ⟨t, ht⟩))) ((QuotientGroup.quotientKerEquivRange
    (restriction (B := B) (M := M) v)).symm ((restriction (B := B) (M := M) v).rangeRestrict s)) = _
  rw [show (restriction (B := B) (M := M) v).rangeRestrict s =
      QuotientGroup.quotientKerEquivRange (restriction (B := B) (M := M) v)
        (QuotientGroup.mk s) from rfl, MulEquiv.symm_apply_apply]
  rfl

end Suzuki.ChartInertia
