/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.Data.Setoid.Basic
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Tactic.Group

/-! Contraction of prime fibers in an integral invariant-ring tower. -/
@[expose] public noncomputable section
namespace Ladic
open scoped Pointwise

def quotientFiberEquiv {α β : Type*} (r : Setoid α) (f : α → β)
    (hr : ∀ x y, r x y ↔ f x = f y) (hf : Function.Surjective f) : Quotient r ≃ β :=
  (Quotient.congrRight hr).trans (Setoid.quotientKerEquivOfSurjective f hf)

theorem quotientFiberEquiv_mk {α β : Type*} (r : Setoid α) (f : α → β)
    (hr : ∀ x y, r x y ↔ f x = f y) (hf : Function.Surjective f) (x : α) :
    quotientFiberEquiv r f hr hf (Quotient.mk r x) = f x := rfl

theorem galoisPrimeFiber_transitive (A B G : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
    (p : Ideal A) (P Q : p.primesOver B) :
    ∃ g : G, g • P.1 = Q.1 :=
  Ideal.exists_smul_eq_of_isGaloisGroup p P.1 Q.1 G

variable (A C B : Type*) [CommRing A] [CommRing C] [CommRing B]
  [Algebra A C] [Algebra A B] [Algebra C B] [IsScalarTower A C B]

def invariantTowerFiberRestriction (p : Ideal A) : p.primesOver B → p.primesOver C :=
  fun P => Ideal.primesOver.mk p (P.1.under C)

theorem invariantTowerFiberRestriction_surjective [Algebra.IsIntegral C B] [FaithfulSMul C B]
    (p : Ideal A) : Function.Surjective (invariantTowerFiberRestriction A C B p) := by
  intro Q
  obtain ⟨P⟩ := (inferInstance : Nonempty (Q.1.primesOver B))
  letI : P.1.LiesOver p := Ideal.LiesOver.trans P.1 Q.1 p
  refine ⟨Ideal.primesOver.mk p P.1, ?_⟩
  exact Subtype.ext (Ideal.over_def P.1 Q.1).symm

section GaloisRepresentative
variable (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]

def galoisTowerFiberRepresentative (p : Ideal A) (P : p.primesOver B) (g : G) : p.primesOver C :=
  invariantTowerFiberRestriction A C B p (Ideal.primesOver.mk p (g⁻¹ • P.1))

theorem galoisTowerFiberRepresentative_surjective [Algebra.IsIntegral C B] [FaithfulSMul C B]
    (p : Ideal A) (P : p.primesOver B) :
    Function.Surjective (galoisTowerFiberRepresentative A C B G p P) := by
  intro Q
  obtain ⟨R, hR⟩ := invariantTowerFiberRestriction_surjective A C B p Q
  obtain ⟨g, hg⟩ := galoisPrimeFiber_transitive A B G p P R
  have hInv : Ideal.primesOver.mk p ((g⁻¹)⁻¹ • P.1) = R := by
    apply Subtype.ext
    simpa only [inv_inv] using hg
  exact ⟨g⁻¹, (congrArg (invariantTowerFiberRestriction A C B p) hInv).trans hR⟩
end GaloisRepresentative

variable (H : Type*) [Group H] [Finite H] [MulSemiringAction H B]
  [SMulCommClass H A B] [SMulCommClass H C B] [Algebra.IsInvariant C B H]

theorem invariantTowerFiberRestriction_eq_iff (p : Ideal A) (P Q : p.primesOver B) :
    invariantTowerFiberRestriction A C B p P = invariantTowerFiberRestriction A C B p Q ↔
      ∃ h : H, h • P = Q := by
  constructor
  · intro h
    have hu : P.1.under C = Q.1.under C := congrArg Subtype.val h
    obtain ⟨h, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq C B H P.1 Q.1 hu
    exact ⟨h, Subtype.ext hh.symm⟩
  · rintro ⟨h, rfl⟩
    exact Subtype.ext (Ideal.under_smul C P.1 h).symm

section GaloisRelation
variable (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]

theorem galoisTowerFiberRepresentative_eq_iff (j : H →* G)
    (hj : ∀ h : H, ∀ J : Ideal B, h • J = j h • J)
    (p : Ideal A) (P : p.primesOver B) (a b : G) :
    galoisTowerFiberRepresentative A C B G p P a =
        galoisTowerFiberRepresentative A C B G p P b ↔
      DoubleCoset.setoid (MulAction.stabilizer G P.1 : Set G) j.range a b := by
  change invariantTowerFiberRestriction A C B p (Ideal.primesOver.mk p (a⁻¹ • P.1)) =
    invariantTowerFiberRestriction A C B p (Ideal.primesOver.mk p (b⁻¹ • P.1)) ↔ _
  rw [invariantTowerFiberRestriction_eq_iff A C B H]
  constructor
  · rintro ⟨h, hh⟩
    have hv : j h • (a⁻¹ • P.1) = b⁻¹ • P.1 :=
      (hj h (a⁻¹ • P.1)).symm.trans (congrArg Subtype.val hh)
    have hs : (b * j h * a⁻¹) • P.1 = P.1 := by
      rw [mul_smul, mul_smul, hv, smul_inv_smul]
    apply DoubleCoset.rel_iff.mpr
    refine ⟨b * j h * a⁻¹, hs, j h⁻¹, ⟨h⁻¹, rfl⟩, ?_⟩
    rw [map_inv]
    group
  · intro hrel
    obtain ⟨i, hi, h, hh, hb⟩ := DoubleCoset.rel_iff.mp hrel
    obtain ⟨c, hc⟩ := hh
    subst h
    have hs : i • P.1 = P.1 := hi
    have his : i⁻¹ • P.1 = P.1 :=
      (congrArg (fun J => i⁻¹ • J) hs.symm).trans (inv_smul_smul i P.1)
    refine ⟨c⁻¹, Subtype.ext ?_⟩
    change c⁻¹ • (a⁻¹ • P.1) = b⁻¹ • P.1
    rw [hj, hb, mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, his, map_inv]
end GaloisRelation

end Ladic
