/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Tactic
import Ree.CoxeterOrderHallArithmetic
import Suzuki.Parameters

/-!
# Kummer descent after physical rigidity

Physical rigidity supplies an equivalence on the kernel of the Kummer
quotient. At infinity, the inertia map surjects onto that quotient and
both representations factor through the same finite Borel quotient.
Coprimality makes the kernel of the Borel quotient alone surject onto
the Kummer quotient. The given equivalence therefore intertwines the
full representations. No splitting of either quotient is required.
-/
namespace Katz.KummerRigidity
open scoped commutatorElement

variable {Γ I C B K V W : Type*}
variable [Group Γ] [Group I] [Group C] [Fintype C] [Group B] [Fintype B]
variable [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

/-- If the inertia map reaches every deck transformation, its Borel
kernel still reaches them all when the two finite orders are coprime. -/
theorem inertiaKernel_surjects (inertia : I →* Γ) (deck : Γ →* C)
    (borel : I →* B) (inertiaSurj : Function.Surjective (deck.comp inertia))
    (coprime : (Fintype.card C).Coprime (Fintype.card B)) (c : C) :
    ∃ i : I, borel i = 1 ∧ deck (inertia i) = c := by
  obtain ⟨i, hi⟩ := inertiaSurj c
  change deck (inertia i) = c at hi
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime
    (coprime.symm.coprime_dvd_right (orderOf_dvd_of_pow_eq_one (pow_card_eq_one (x := c))))
  refine ⟨(i ^ Fintype.card B) ^ m, ?_, ?_⟩
  · rw [map_pow, map_pow, pow_card_eq_one, one_pow]
  · simpa only [map_pow, hi] using hm

/-- An equivalence given on the Kummer cover descends once both inertia
representations are read through a finite quotient of coprime order. -/
def descendEquiv [FiniteDimensional K V] [FiniteDimensional K W]
    (inertia : I →* Γ) (deck : Γ →* C) (borel : I →* B)
    (inertiaSurj : Function.Surjective (deck.comp inertia))
    (coprime : (Fintype.card C).Coprime (Fintype.card B))
    (ρ : Representation K Γ V) (σ : Representation K Γ W)
    (ρB : Representation K B V) (σB : Representation K B W)
    (localρ : ∀ i, ρ (inertia i) = ρB (borel i))
    (localσ : ∀ i, σ (inertia i) = σB (borel i))
    (upstairs : Representation.Equiv (ρ.comp deck.ker.subtype) (σ.comp deck.ker.subtype)) :
    ρ.Equiv σ := by
  refine Representation.Equiv.mk upstairs.toLinearEquiv fun g => ?_
  obtain ⟨i, hiB, hiC⟩ := inertiaKernel_surjects inertia deck borel inertiaSurj coprime (deck g)
  let h : deck.ker := ⟨(inertia i)⁻¹ * g, by simp [hiC]⟩
  have hg : g = inertia i * h := by simp [h]
  have hρ : ρ (inertia i) = 1 := by rw [localρ, hiB, map_one]
  have hσ : σ (inertia i) = 1 := by rw [localσ, hiB, map_one]
  have hρg : ρ g = ρ (h : Γ) :=
    (congrArg ρ hg).trans ((map_mul ρ (inertia i) h).trans (by rw [hρ, one_mul]))
  have hσg : σ g = σ (h : Γ) :=
    (congrArg σ hg).trans ((map_mul σ (inertia i) h).trans (by rw [hσ, one_mul]))
  rw [hρg, hσg]
  exact upstairs.toIntertwiningMap.isIntertwining' h

/-- Pullback along an abelian deck quotient preserves any surjection onto a
nonabelian simple group. In particular the restricted Gross torsor stays
geometrically connected, and its faithful irreducible pushout stays irreducible. -/
theorem simpleImage_surjects_on_ker {A G : Type*} [CommGroup A] [Group G] [IsSimpleGroup G]
    (deck : Γ →* A) (gross : Γ →* G) (grossSurj : Function.Surjective gross)
    (nonabelian : ∃ x y : G, x * y ≠ y * x) :
    Function.Surjective (gross.comp deck.ker.subtype) := by
  have normal : (deck.ker.map gross).Normal := (MonoidHom.normal_ker deck).map gross grossSurj
  rcases normal.eq_bot_or_eq_top with trivial | full
  · obtain ⟨x, y, hxy⟩ := nonabelian
    obtain ⟨u, hu⟩ := grossSurj x
    obtain ⟨v, hv⟩ := grossSurj y
    have mem : ⁅x, y⁆ ∈ deck.ker.map gross := by
      refine ⟨⁅u, v⁆, ?_, by rw [map_commutatorElement, hu, hv]⟩
      show deck ⁅u, v⁆ = 1
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
    rw [trivial, Subgroup.mem_bot] at mem
    exact (hxy (commutatorElement_eq_one_iff_mul_comm.mp mem)).elim
  · intro g
    have mem : g ∈ deck.ker.map gross := by rw [full]; exact Subgroup.mem_top _
    obtain ⟨u, hu, hUg⟩ := mem
    exact ⟨⟨u, hu⟩, hUg⟩

/-- The Suzuki Coxeter quotient and the wild-point Borel have coprime orders. -/
theorem suzukiCoprime (n : ℕ) :
    (Suzuki.e n).Coprime (Suzuki.q n ^ 2 * (Suzuki.q n - 1)) := by
  have hc : (Suzuki.e n).Coprime (Suzuki.q n) :=
    (Nat.coprime_two_right.mpr (Suzuki.e_odd n)).pow_right (2 * n + 1)
  exact (hc.pow_right 2).mul_right (Suzuki.e_coprime_q_sub_one n)

/-- The Ree Coxeter quotient and the wild-point Borel have coprime orders. -/
theorem reeCoprime (n : ℕ) : (Ree.e n).Coprime (Ree.q n ^ 3 * (Ree.q n - 1)) :=
  ((Ree.coxeterOrder_coprime_q n).pow_right 3).mul_right
    (Ree.coxeterOrder_coprime_q_sub_one n)

end Katz.KummerRigidity
