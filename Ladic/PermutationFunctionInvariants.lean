/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! Invariants of the ordinary permutation representation on functions are
functions on the orbit quotient. The dimension computation is independent
of semisimplicity or division by the group order. -/

@[expose] public noncomputable section
namespace Ladic

variable (k G X : Type*) [Field k] [Group G] [MulAction G X]

def permutationFunctions : Representation k G (X → k) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ • x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_smul]

def permutationFunctionsInvariantsEquiv :
    (Quotient (MulAction.orbitRel G X) → k) ≃ₗ[k]
      (permutationFunctions k G X).invariants where
  toFun F := ⟨fun x => F ⟦x⟧, fun g => by
    funext x
    change F ⟦g⁻¹ • x⟧ = F ⟦x⟧
    exact congrArg F (Quotient.sound' ⟨g⁻¹, rfl⟩)⟩
  invFun f := Quotient.lift (fun x => f.val x) (by
    rintro x y ⟨g, rfl⟩
    have he := congrFun (f.property g⁻¹) y
    change f.val ((g⁻¹)⁻¹ • y) = f.val y at he
    simpa only [inv_inv] using he)
  left_inv F := by
    funext x
    induction x using Quotient.inductionOn' with | _ x
    rfl
  right_inv f := by apply Subtype.ext; rfl
  map_add' F H := by apply Subtype.ext; rfl
  map_smul' a F := by apply Subtype.ext; rfl

theorem permutationFunctions_invariants_finrank [Finite X] :
    Module.finrank k (permutationFunctions k G X).invariants =
      Nat.card (Quotient (MulAction.orbitRel G X)) := by
  letI := Fintype.ofFinite (Quotient (MulAction.orbitRel G X))
  rw [← (permutationFunctionsInvariantsEquiv k G X).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- Burnside's formula when every nonidentity element fixes exactly one
point. This applies to each positive Ree ramification subgroup. -/
theorem orbit_card_mul_of_unique_nonidentity_fixed [Finite G] [Finite X]
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy X g) = 1) :
    Nat.card (Quotient (MulAction.orbitRel G X)) * Nat.card G =
      Nat.card X + (Nat.card G - 1) := by
  classical
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite (Quotient (MulAction.orbitRel G X))
  letI (g : G) := Fintype.ofFinite (MulAction.fixedBy X g)
  have h1 : Fintype.card (MulAction.fixedBy X (1 : G)) = Fintype.card X := by
    exact Fintype.card_congr
      { toFun := Subtype.val
        invFun := fun x => ⟨x, one_smul G x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : G)), h1]
  have he : (∑ g ∈ Finset.univ.erase (1 : G), Fintype.card (MulAction.fixedBy X g)) =
      Fintype.card G - 1 := by
    calc
      _ = ∑ _g ∈ Finset.univ.erase (1 : G), 1 := by
        apply Finset.sum_congr rfl
        intro g hg
        exact (Nat.card_eq_fintype_card).symm.trans
          (hfix g (Finset.ne_of_mem_erase hg))
      _ = _ := by simp
  simp only [he, Nat.card_eq_fintype_card, add_comm]

end Ladic
